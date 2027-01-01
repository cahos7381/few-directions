/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatGrid

/-!
# One common horizontal center and radius
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver.Selection

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z U₀ V₀ : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves
variable {α β : Type*}

theorem Oriented.short (hh : Oriented E F) (he : ∀ e ∈ E, Angles.Short P K e) :
    ∀ e ∈ F, Angles.Short P K e := by
  intro e hf
  rcases hh with h|h
  · exact he e (h hf)
  obtain ⟨f,hf₁,rfl⟩ := mem_image.mp (h hf)
  exact (he f hf₁).swap

def firstPay (d : ℕ) := (2*gridPrice d)*(2*(2*d))
def secondPay (d : ℕ) := (2*(4*d))*(2*d)
def narrowPay (d : ℕ) := 2*secondPay (firstPay d)

theorem center (hc : Rank.Projection.Clean P) (he : ∀ e ∈ E, Angles.Short P K e)
    (hd : Dense P d E) (hn : gridPrice d ≤ P.card) (hd' : 0 < d) :
    ∃ z ∈ P, ∃ F, Oriented E F ∧ Dense P (firstPay d) F ∧
      ∀ e ∈ F, 15*horizontal z e.1 ≤ horizontal z e.2 := by
  have hp := (show 0 < gridPrice d by unfold gridPrice;positivity).trans_le hn
  obtain ⟨s,hs,F,hf,hF,hf'⟩ := wet hc (fun _ h => (he _ h).1) hd hn hd'
  obtain ⟨z,hz,G,hg,hG,hg'⟩ := large_vote hp hF (fun e => crowd P e.1 (horizontal e.1 e.2))
    (fun _ _ => filter_subset _ _) hf' hs
  refine ⟨z,hz,G,hf.mono hg,hG,?_⟩
  intro e he
  have h₁ := (mem_filter.mp (hg' e he)).2
  have h₂ := abs_sub_le e.2.re z.re e.1.re
  unfold horizontal at h₁ ⊢
  rw [abs_sub_comm z.re e.1.re] at h₁ h₂
  linarith only [h₁,h₂]

def higher (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (p : ℂ → ℝ) (e : ℂ × ℂ) :=
  P.filter fun z => (z,e.2) ∈ E ∧ p e.1 ≤ p z

def ManyHigher (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (p : ℂ → ℝ) (s : ℕ) (e : ℂ × ℂ) :=
  s ≤ (higher P E p e).card

theorem few_higher (he : E ⊆ P.offDiag) (p : ℂ → ℝ) (s : ℕ) :
    (E.filter fun e => ¬ManyHigher P E p s e).card ≤ s*P.card := by
  let F := E.filter fun e => ¬ManyHigher P E p s e
  apply card_le_mul_card_image_of_maps_to (f:=Prod.snd)
  · exact fun _ h => (mem_offDiag.mp (he (mem_filter.mp h).1)).2.1
  intro y _
  let V := F.filter fun e => e.2=y
  change V.card ≤ s
  rcases V.eq_empty_or_nonempty with hv|hv
  · simp [hv]
  obtain ⟨e,he',hmin⟩ := exists_min_image V (fun e => p e.1) hv
  obtain ⟨hF,hy⟩ := mem_filter.mp he'
  have h₁ := lt_of_not_ge (mem_filter.mp hF).2
  apply le_trans _ h₁.le
  apply card_le_card_of_injOn Prod.fst
  · intro f hf
    obtain ⟨hf',hy'⟩ := mem_filter.mp hf
    have hfe := (mem_filter.mp hf').1
    exact mem_filter.mpr ⟨(mem_offDiag.mp (he hfe)).1,by rw [hy,←hy'];exact hfe,hmin _ hf⟩
  exact fun _ h _ h' h₁ => Prod.ext h₁ ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)

theorem common_cut (he : E ⊆ P.offDiag) (hd : Dense P d E) (p : ℂ → ℝ)
    (hn : 4*d ≤ P.card) (hd' : 0 < d) :
    ∃ z ∈ P, ∃ F ⊆ E, Dense P (secondPay d) F ∧
      ∀ e ∈ F, (z,e.2) ∈ E ∧ p e.1 ≤ p z := by
  have hp := (show 0 < 4*d by positivity).trans_le hn
  obtain ⟨s,_,hs,hn'⟩ := mass_level (by positivity : 0 < 4*d) hn
  have h₁ : Saves P (4*d) E (ManyHigher P E p s) := by
    unfold Saves
    apply (Nat.mul_le_mul_left _ (few_higher he p s)).trans
    rw [←mul_assoc,sq]
    exact Nat.mul_le_mul_right _ hs
  obtain ⟨G,hg,hG,h'⟩ := dense_trim hd _ h₁
  obtain ⟨z,hz,F,hf,hF,hf'⟩ := large_vote hp hG (higher P E p)
    (fun _ _ => filter_subset _ _) h' hn'
  exact ⟨z,hz,F,hf.trans hg,hF,fun _ h => (mem_filter.mp (hf' _ h)).2⟩

structure Narrow (P : Finset ℂ) (F : Finset (ℂ × ℂ)) (K : ℕ) (z : ℂ) (r₀ : ℝ) : Prop where
  short : ∀ e ∈ F, Angles.Short P K e
  left : ∀ e ∈ F, horizontal z e.1 ≤ r₀
  right : ∀ e ∈ F, 15*r₀ ≤ horizontal z e.2
  sign : (∀ e ∈ F, z.re < e.2.re) ∨ (∀ e ∈ F, e.2.re < z.re)

theorem narrow (hc : Rank.Projection.Clean P) (he : ∀ e ∈ E, Angles.Short P K e)
    (hd : Dense P d E) (hn : gridPrice d ≤ P.card) (hd' : 0 < d)
    (hn' : 4*firstPay d ≤ P.card) :
    ∃ z r₀ F, Oriented E F ∧ Dense P (narrowPay d) F ∧ Narrow P F K z r₀ := by
  obtain ⟨z,_,G,hg,hG,hg'⟩ := center hc he hd hn hd'
  have hh := hg.short he
  obtain ⟨x,_,U,hu,hU,hu'⟩ := common_cut (fun _ h => (hh _ h).1) hG (horizontal z) hn'
    (by unfold firstPay gridPrice; positivity)
  obtain ⟨F,hf,hF,hf'⟩ := dense_half hU (fun e => z.re < e.2.re)
  refine ⟨z,horizontal z x,F,hg.mono (hf.trans hu),hF,fun _ h => hh _ (hu (hf h)),
    fun _ h => (hu' _ (hf h)).2,fun _ h => hg' _ (hu' _ (hf h)).1,?_⟩
  rcases hf' with hl|hr
  · exact Or.inl hl
  right
  intro e h
  have he := hu (hf h)
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp (hh _ he).1
  refine lt_of_le_of_ne (not_lt.mp (hr _ h)) ?_
  intro h'
  have hu := hg' e he
  unfold horizontal at hu
  rw [h',sub_self,abs_zero] at hu
  have h₁ : |e.1.re-z.re| = 0 := by linarith only [hu,abs_nonneg (e.1.re-z.re)]
  exact hc.re_ne hx hy hn ((sub_eq_zero.mp (abs_eq_zero.mp h₁)).trans h'.symm)

end Directions.BandGap.Lift.TwoObserver.Selection
