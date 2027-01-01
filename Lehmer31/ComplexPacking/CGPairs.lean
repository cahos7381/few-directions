/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGSimilarities

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Two direct similarities with the same linear part suffice. -/

theorem pair_of_similarity (h : SimilarityGap) : PairGap := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun A q hq => ?_⟩
  have hu := h A {0,1} q (by simp) hq
  rw [show exits A q {0,1} = A.filter (fun x => q*x ∉ A ∨ q*x+1 ∉ A) by ext; simp [exits],
    cost,show ({0,1}:Finset ℂ).card=2 by simp] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact add_le_add_right (Real.log_le_log (by positivity) (by push_cast; linarith)) _

theorem missed_pair {q : ℂ} (hq : 1<‖q‖) (A : Finset ℂ) :
    (A.filter fun x => q*x ∉ A ∨ q*x+1 ∉ A).card ≤
    (A.image (· + 1) \ A).card + (A.image (q * ·) \ A).card := by
  let B := A.filter fun x => q*x ∉ A ∨ q*x+1 ∉ A
  let X := A.image (·+1) \ A
  let Y := A.image (q*·) \ A
  have hs : B.image (q*·) ⊆ X.image (·-1) ∪ Y := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hx⟩ := mem_filter.mp hx
    by_cases hm : q*x∈A
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_sdiff.mpr
        ⟨mem_image_of_mem _ hm,hx.resolve_left (not_not.mpr hm)⟩,add_sub_cancel_right _ _⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ ha,hm⟩)
  have he := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))
  rw [card_image_of_injective _ (fun _ _ e => mul_left_cancel₀ (nonzero hq) e)] at he
  exact he

theorem pair_constant {C : ℝ} (hC : 0<C)
    (h : ∀ (A : Finset ℂ) (q : ℂ), 1<‖q‖ →
      (A.card:ℝ) ≤ C * (A.filter fun x => q*x ∉ A ∨ q*x+1 ∉ A).card * (1+Real.log (1+A.card:ℝ)))
    {q : ℂ} (hq : 1<‖q‖) (hi : IsIntegral ℤ q) : 1 ≤ C * Real.log (mass q) := by
  apply ge_of_tendsto ((ceilingRate_tendsto q).const_mul C)
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨A,_,_,hl,hu,he⟩ := tower_witness hq hn
  apply lower_rate hn hl (tower_upper hi hn hu) _ hC (h A q hq)
  exact (Nat.mul_le_mul_left _ ((missed_pair hq A).trans (by omega))).trans he

theorem lehmer_of_pair (h : PairGap) : Lehmer := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨Real.exp (1/C),Real.one_lt_exp_iff.mpr (by positivity),fun q hq hi => ?_⟩
  rw [←Real.le_log_iff_exp_le (mass_positive hi),div_le_iff₀ hC,mul_comm]
  exact pair_constant hC h hq hi

theorem similarity_iff_lehmer : SimilarityGap ↔ Lehmer :=
  ⟨fun h => lehmer_of_pair (pair_of_similarity h),fun h => similarity_of_affine (affine_of_lehmer h)⟩

theorem pair_iff_lehmer : PairGap ↔ Lehmer :=
  ⟨lehmer_of_pair,fun h => pair_of_similarity (similarity_iff_lehmer.mpr h)⟩

end ComplexGap

end Directions.Critical
