/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfGrid

/-!
# Sparsity of two-companion records with a fixed orientation
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


def doubles (P : Finset ℂ) (S L M H : ℕ) (up : Bool) :=
  P.offDiag.filter (Double P S L M H up)

theorem costs (hq : 0 < q) (hc : Rank.Projection.Clean P) (hb : LineBound P B)
    (hd : (lines P).card ≤ D*P.card) (hs : 0 < S) (hn : S*S ≤ P.card)
    (hk : K = 2304*q) (hc' : C = q*K) (hb' : 18*q*B ≤ P.card)
    (hf : q*(K*(D+1))*(loss L M+2*H) ≤ S)
    (hgrid : ∀ E : Finset (ℂ × ℂ), (∀ e ∈ E, Good P S K C L M H up e) → q*E.card ≤ P.card^2) :
    q*(doubles P S L M H up).card ≤ 6*P.card^2 := by
  let X := (doubles P S L M H up).filter (Short P K)
  let A := X.filter fun e => border S H (tick P e.1 e.2)
  let W := X.filter fun e => spill P S L M (tick P e.1 e.2/S) e.1
  let Y := X.filter (Heavy P S C)
  let Z := X.filter fun e => Heavy P S C e.swap
  let G := X.filter (Good P S K C L M H up)
  have hu : doubles P S L M H up ⊆ Rich.richPairs P K ∪ A ∪ W ∪ Y ∪ Z ∪ G := by
    intro e h
    simp only [mem_union]
    by_cases ht : K ≤ Rich.occupancy P e.1 e.2
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨(mem_filter.mp h).1,ht⟩)))))
    have he : Short P K e := ⟨(mem_filter.mp h).1,lt_of_not_ge ht⟩
    have hx : e ∈ X := mem_filter.mpr ⟨h,he⟩
    by_cases ha : border S H (tick P e.1 e.2)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hx,ha⟩)))))
    by_cases hw : spill P S L M (tick P e.1 e.2/S) e.1
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hx,hw⟩))))
    by_cases hy : Heavy P S C e
    · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hx,hy⟩)))
    by_cases hz : Heavy P S C e.swap
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hx,hz⟩))
    exact Or.inr (mem_filter.mpr ⟨hx,(mem_filter.mp h).2,he,ha,hw,hy,hz⟩)
  have hh (e) (h : e ∈ X) := (mem_filter.mp h).2
  have hn' := (Nat.le_mul_of_pos_right S hs).trans hn
  have h₁ : q*(K*(D+1))*(2*H) ≤ S :=
    (Nat.mul_le_mul_left _ (Nat.le_add_left ..)).trans hf
  have h₂ : q*(K*(D+1))*loss L M ≤ S :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans hf
  have h₃ {H : Finset (ℂ × ℂ)} (h : H.card*C ≤ K*P.card^2) :
      q*H.card ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < K by rw [hk];positivity)
    rw [←mul_assoc,mul_comm K q,←hc',mul_comm C]
    exact h
  apply Angles.budget hu
  · rw [hk];exact rich_charge hq hb hb'
  · exact fee hs (border_charge hc hs hn' hd
      (fun _ h => hh _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)) h₁
  · exact fee hs (spill_charge hc hs hn hd
      (fun _ h => hh _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)) h₂
  · exact h₃ (heavy_charge hc hs (fun _ h => hh _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2))
  · exact h₃ (reverse_charge hc hs (fun _ h => hh _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2))
  exact hgrid G (fun _ h => (mem_filter.mp h).2)


theorem doubles_sparse (q D H : ℕ) :
    ∃ R F, 0 < R ∧ R ≤ F ∧ ∀ {P : Finset ℂ} {B S L M : ℕ} {up : Bool},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      S*S ≤ P.card → F*(B+1)^(Rich.power R+1) < S → SmallTraces P S R →
      F*(loss L M+2*H) < S → q*(doubles P S L M H up).card < P.card^2 := by
  let a := 6*(q+1)
  let K := 2304*a
  let C := a*K
  let d := 2*(D+1)
  obtain ⟨R,hR,h⟩ := anchored_grid (a*d) C H
  let F := a*(K*(D+1)) + R + 18*a
  refine ⟨R,F,hR,by unfold F;omega,?_⟩
  intro P B S L M up hc hb hd hn ht hg hf
  have hs : 0 < S := by omega
  have hn' := (Nat.le_mul_of_pos_right S hs).trans hn
  have h₁ : R*(B+1)^(Rich.power R+1) < S :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show R ≤ F by unfold F;omega)) ht
  have h₂ : 18*a*B ≤ P.card := by
    apply le_trans _ (ht.le.trans hn')
    exact Nat.mul_le_mul (Nat.le_add_left ..)
      ((Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
  have h₃ : a*(K*(D+1))*(loss L M+2*H) ≤ S :=
    (Nat.mul_le_mul_right _ (show a*(K*(D+1)) ≤ F by unfold F;omega)).trans hf.le
  have hgrid (E : Finset (ℂ × ℂ)) (he : ∀ e ∈ E, Good P S K C L M H up e) :
      a*E.card ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d by unfold d;positivity)
    rw [←mul_assoc,mul_comm d a]
    exact h hc hb hd h₁ hg hn' he
  have hh := costs (show 0 < a by unfold a;omega) hc hb hd hs hn rfl rfl h₂ h₃ hgrid
  have hn'' : 0 < P.card^2 := pow_pos (hs.trans_le hn') 2
  unfold a at hh
  rw [mul_assoc,add_mul,one_mul] at hh
  by_cases he : (doubles P S L M H up).card = 0
  · rw [he,mul_zero];exact hn''
  omega

end Directions.BandGap.Lift.Shelves
