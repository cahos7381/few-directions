/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatSpacing

/-!
# Summing spacing costs over disjoint bins and all true labels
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
variable {α β : Type*} {z : ℂ} {r₀ w₀ : ℝ} {p₀ : ℂ → ℝ}

variable {β₀ : ℤ} {ε Λ : ℝ} {ω : ℕ → ℝ}

namespace Geometry

variable (h : Geometry P F K)

theorem all_bins (hh : h.Refit C W G) (hs : E ⊆ G) (hq : 0 < q) (hm : 0 < M)
    (hε : |ε| = 1) (hg : ∀ e ∈ E, OneSide.Gap P ω M ε e)
    (hd : ∀ e ∈ E, Limited P W (limitRatio 16 q*M) ω e)
    (hu : U₀ ⊆ E \ blind P q E) (ht : ∀ e ∈ U₀, label P e=t) :
    q*U₀.card ≤ 5*K*P.card := by
  have hf := (((hu.trans sdiff_subset).trans hs).trans hh.sub)
  have hy (e) (he : e ∈ U₀) : h.yi e.2 ∈ h.rightKeys :=
    mem_image_of_mem _ (mem_image_of_mem _ (hf he))
  apply le_trans _ (Nat.mul_le_mul_left (5*K) h.ys_sum)
  rw [←sum_keys (fun e : ℂ × ℂ => h.yi e.2) hy,mul_sum,mul_sum]
  apply sum_le_sum
  intro a _
  exact h.bin_column hh hs hq hm hε hg hd ((filter_subset _ _).trans hu)
    (fun _ h' => ht _ (mem_filter.mp h').1) (fun _ h' => (mem_filter.mp h').2)

theorem spacing_sum (hh : h.Refit C W G) (hs : E ⊆ G) (hq : 0 < q) (hm : 0 < M)
    (hε : |ε| = 1) (hg : ∀ e ∈ E, OneSide.Gap P ω M ε e)
    (hd : ∀ e ∈ E, Limited P W (limitRatio 16 q*M) ω e)
    (hl : (lines P).card ≤ D*P.card) :
    q*E.card ≤ (5*K+2)*D*P.card^2 := by
  let V := E \ blind P q E
  have he : E ⊆ P.offDiag := fun _ h' => (h.narrow.short _ (hh.sub (hs h'))).1
  have ha (e) (h' : e ∈ V) : label P e ∈ Finset.range (slopeSet P).card :=
    mem_range.mpr (Angles.label_bound (he (mem_sdiff.mp h').1))
  have ht : q*V.card ≤ (lines P).card*(5*K*P.card) := by
    rw [←sum_keys (label P) ha,mul_sum]
    apply le_trans (sum_le_card_nsmul _ _ (5*K*P.card) ?_)
    · rw [smul_eq_mul,card_range,card_lines]
      exact Nat.mul_le_mul_right _ card_image_le
    intro t _
    exact h.all_bins (t:=t) hh hs hq hm hε hg hd (filter_subset _ _) (fun _ h' => (mem_filter.mp h').2)
  have h₁ := blind_bound he q
  have h₂ : E ⊆ V ∪ blind P q E := by
    intro e h'
    by_cases he' : e ∈ blind P q E
    · exact mem_union_right _ he'
    exact mem_union_left _ (mem_sdiff.mpr ⟨h',he'⟩)
  apply (Nat.mul_le_mul_left _ ((card_le_card h₂).trans (card_union_le ..))).trans
  rw [mul_add]
  calc
    _ ≤ (lines P).card*(5*K*P.card)+2*P.card*(lines P).card := Nat.add_le_add ht h₁
    _ ≤ D*P.card*(5*K*P.card)+2*P.card*(D*P.card) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_left _ hl)
    _ = _ := by ring

def spacingPrice (D K q : ℕ) := q*((5*K+2)*D)+1

theorem sparse_spacing (hh : h.Refit C W G) (hs : E ⊆ G) (hm : 0 < M)
    (hε : |ε| = 1) (hg : ∀ e ∈ E, OneSide.Gap P ω M ε e)
    (hd : ∀ e ∈ E, Limited P W (limitRatio 16 (spacingPrice D K q)*M) ω e)
    (hl : (lines P).card ≤ D*P.card) : q*E.card ≤ P.card^2 := by
  have ht := h.spacing_sum hh hs (Nat.succ_pos _) hm hε hg hd hl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < spacingPrice D K q from Nat.succ_pos _)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ ht).trans
  rw [←mul_assoc q]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
