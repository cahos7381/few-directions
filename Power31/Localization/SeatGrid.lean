/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatAverage

/-!
# A narrow origin group for a dense family of edges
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

def crowd (P : Finset ℂ) (x : ℂ) (D : ℝ) := P.filter fun z => 16*horizontal x z ≤ D

def Dry (P : Finset ℂ) (s : ℕ) (e : ℂ × ℂ) :=
  (crowd P e.1 (horizontal e.1 e.2)).card < s ∧
  (crowd P e.2 (horizontal e.1 e.2)).card < s

def part (x : ℂ) (D : ℝ) (y : ℂ) := ⌊((y.re-x.re+D)*256)/D⌋₊

theorem part_bounds {D : ℝ} (hd : 0 < D) (hy : horizontal x y ≤ D) :
    (part x D y:ℝ)*D ≤ (y.re-x.re+D)*256 ∧
    (y.re-x.re+D)*256 < ((part x D y:ℝ)+1)*D := by
  have h := (abs_le.mp hy).1
  have hu : 0 ≤ (y.re-x.re+D)*256/D :=
    div_nonneg (mul_nonneg (by linarith) (by norm_num)) hd.le
  exact ⟨(le_div_iff₀ hd).mp (Nat.floor_le hu),(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩

theorem part_range {D : ℝ} (hd : 0 < D) (hy : horizontal x y ≤ D) :
    part x D y ∈ Finset.range 513 := by
  have hh := (part_bounds hd hy).1
  have h₁ : (part x D y:ℝ) ≤ 512 := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [hh,(abs_le.mp hy).2]
  exact mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast h₁))

theorem part_close {D : ℝ} (hd : 0 < D) (hy : horizontal x y ≤ D) (hu : horizontal x u ≤ D)
    (h : part x D y = part x D u) : 256*horizontal y u ≤ D := by
  obtain ⟨h₁,h₂⟩ := part_bounds hd hy
  obtain ⟨h₃,h₄⟩ := part_bounds hd hu
  rw [h] at h₁ h₂
  apply (le_div_iff₀' (by norm_num : (0:ℝ)<256)).mp
  exact abs_le.mpr ⟨by linarith only [h₁,h₄,h₂,h₃],by linarith only [h₁,h₄,h₂,h₃]⟩

theorem dry_row (hc : Rank.Projection.Clean P) (he : E ⊆ P.offDiag)
    (hh : ∀ e ∈ E, Dry P s e) (hx : ∀ e ∈ E, e.1=x) : E.card ≤ 514*s := by
  rcases E.eq_empty_or_nonempty with rfl|hE
  · simp
  obtain ⟨e,hE,hmax⟩ := exists_max_image E (fun e => horizontal x e.2) hE
  let D := horizontal x e.2
  have hd : 0 < D := by
    obtain ⟨hx',hy,hn⟩ := mem_offDiag.mp (he hE)
    unfold D
    rw [←hx e hE]
    exact abs_pos.mpr (sub_ne_zero.mpr (hc.re_ne hx' hy hn).symm)
  let L := E.filter fun f => 16*horizontal x f.2 ≤ D
  let U := E.filter fun f => ¬16*horizontal x f.2 ≤ D
  have hL : L.card ≤ s := by
    have hm := (hh _ hE).1
    rw [hx e hE] at hm
    apply le_trans _ hm.le
    apply card_le_card_of_injOn Prod.snd
    · intro f hf
      obtain ⟨hf,hh⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨(mem_offDiag.mp (he hf)).2.1,hh⟩
    intro f hf g hg h
    exact Prod.ext ((hx _ (mem_filter.mp hf).1).trans (hx _ (mem_filter.mp hg).1).symm) h
  have hU : U.card ≤ s*(Finset.range 513).card := by
    apply card_le_mul_card_image_of_maps_to (f:=fun f => part x D f.2)
    · exact fun f hf => part_range hd (hmax f (mem_filter.mp hf).1)
    intro j _
    let V := U.filter fun f => part x D f.2=j
    change V.card ≤ s
    rcases V.eq_empty_or_nonempty with hv|⟨f,hf⟩
    · rw [hv,card_empty]
      exact Nat.zero_le _
    obtain ⟨hf,hj⟩ := mem_filter.mp hf
    obtain ⟨hf,hd'⟩ := mem_filter.mp hf
    have hm := (hh _ hf).2
    rw [hx f hf] at hm
    apply le_trans _ hm.le
    apply card_le_card_of_injOn Prod.snd
    · intro g hg
      obtain ⟨hg,hj'⟩ := mem_filter.mp hg
      obtain ⟨hg,_⟩ := mem_filter.mp hg
      refine mem_filter.mpr ⟨(mem_offDiag.mp (he hg)).2.1,?_⟩
      have h₁ := part_close hd (hmax f hf) (hmax g hg) (hj.trans hj'.symm)
      exact (by linarith only [h₁,hd'] : 16*horizontal f.2 g.2 ≤ horizontal x f.2)
    intro a ha b hb h
    exact Prod.ext ((hx _ (mem_filter.mp (mem_filter.mp ha).1).1).trans
      (hx _ (mem_filter.mp (mem_filter.mp hb).1).1).symm) h
  rw [card_range] at hU
  have hsum : L.card+U.card=E.card := card_filter_add_card_filter_not _
  omega

theorem dry_bound (hc : Rank.Projection.Clean P) (he : E ⊆ P.offDiag) (s : ℕ) :
    (E.filter (Dry P s)).card ≤ 514*s*P.card := by
  apply card_le_mul_card_image_of_maps_to (f:=Prod.fst)
  · exact fun _ h => (mem_offDiag.mp (he (mem_filter.mp h).1)).1
  intro x _
  apply dry_row (x:=x) hc
  · exact fun _ h => he (mem_filter.mp (mem_filter.mp h).1).1
  · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
  exact fun _ h => (mem_filter.mp h).2

def gridPrice (d : ℕ) := 4*d*514

theorem wet (hc : Rank.Projection.Clean P) (he : E ⊆ P.offDiag)
    (hd : Dense P d E) (hn : gridPrice d ≤ P.card) (hd' : 0 < d) :
    ∃ s, P.card ≤ 2*gridPrice d*s ∧ ∃ F, Oriented E F ∧ Dense P (2*(2*d)) F ∧
      ∀ e ∈ F, s ≤ (crowd P e.1 (horizontal e.1 e.2)).card := by
  obtain ⟨s,_,hs,hn'⟩ := mass_level (show 0 < gridPrice d by unfold gridPrice; positivity) hn
  have hh : 4*d*(E.filter (Dry P s)).card ≤ P.card^2 := by
    apply (Nat.mul_le_mul_left _ (dry_bound hc he s)).trans
    rw [←mul_assoc,←mul_assoc,sq]
    exact Nat.mul_le_mul_right _ hs
  obtain ⟨G,hg,hG,hu⟩ := dense_trim hd _ (Saves.avoids hh)
  obtain ⟨F,hf,hF,hf'⟩ := dense_half hG (fun e => s ≤ (crowd P e.1 (horizontal e.1 e.2)).card)
  refine ⟨s,hn',?_⟩
  rcases hf' with ha|ha
  · exact ⟨F,Or.inl (hf.trans hg),hF,ha⟩
  refine ⟨F.image Prod.swap,Or.inr (image_mono _ (hf.trans hg)),?_,?_⟩
  · unfold Dense
    rw [card_image_of_injective _ Prod.swap_injective]
    exact hF
  intro e he'
  obtain ⟨f,hf',rfl⟩ := mem_image.mp he'
  have h₁ : horizontal f.2 f.1 = horizontal f.1 f.2 := abs_sub_comm _ _
  rw [Prod.fst_swap,Prod.snd_swap,h₁]
  exact le_of_not_gt fun h => hu _ (hf hf') ⟨lt_of_not_ge (ha _ hf'),h⟩

end Directions.BandGap.Lift.TwoObserver.Selection
