module

public import Directions.Reduction.BaryTriple

/-!
# An active pair gives a nonzero first derivative upon removing one endpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bary

open scoped Classical
open Wiring Jet Polynomial
variable {P S A T : Finset ℂ} {x y z p q a b : ℂ} {t u d : ℝ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem active_of_edge (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P) (he : x ≠ y)
    (ht : slope x y = t) : x ∈ activeSet P t := by
  rw [active_iff hp]
  exact ⟨hx,fun h => (mem_sdiff.mp ((weight_root hp hx _).mp h)).2 (ht ▸ ray_mem hy he)⟩

theorem pair_at (hp : Regular P) (ht : t ∈ slopeSet P) :
    ∃ x ∈ activeSet P t, ∃ y ∈ activeSet P t, x ≠ y ∧ slope x y = t := by
  obtain ⟨a,ha,heq⟩ := mem_image.mp ht
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp ha
  have hs : slope y x = t := heq
  have hs' := (slope_symm x y).trans hs
  exact ⟨x,active_of_edge hp hx hy hne hs',y,active_of_edge hp hy hx hne.symm hs,hne,hs'⟩

theorem nonzero_rest (hp : Regular P) (hs : S ⊆ P) (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) (ht : slope x y = t) :
    (factor ((S.erase x).erase y) x).eval t ≠ 0 :=
  rest_nonzero (subset_regular hp hs) hx hy hne ht

theorem at_active (hp : Regular P) (hs : S ⊆ P) (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) (ht : slope x y = t) :
    (derivative (factor (S.erase x) x)).eval t ≠ 0 := by
  have hr := nonzero_rest hp hs hx hy hne ht
  have hr' := hp.re_ne (hs hx) (hs hy) hne
  have he : factor (S.erase x) x =
      factor ((S.erase x).erase y) x * (track x-track y) :=
    (prod_erase_mul (S.erase x) (fun z => track x-track z) (mem_erase.mpr ⟨hne.symm,hy⟩)).symm
  subst t
  rw [he,track_sub hr',derivative_mul,derivative_mul,derivative_sub,derivative_C,
    derivative_C,derivative_X]
  simp [hr,sub_ne_zero.mpr hr']

theorem forced (hp : Regular P) (hs : S ⊆ P) (ht : activeSet P t ⊆ S)
    (hx : x ∈ activeSet P t) (hy : y ∈ activeSet P t) (hne : x ≠ y)
    (he : slope x y = t) :
    (derivative (mix P (S.erase x) 0)).eval t ≠ 0 := by
  have hw := ((active_iff hp).mp hx).2
  rw [mix,map_sum,eval_finsetSum,sum_eq_single_of_mem x (hs (ht hx))]
  · rw [pow_zero,one_mul,derivative_mul,eval_add,eval_mul,eval_mul,eval_pow]
    have hf : (factor (S.erase x) x).eval t = 0 := by
      rw [factor,eval_prod]
      exact prod_eq_zero (mem_erase.mpr ⟨hne.symm,ht hy⟩)
        (by rw [eval_sub,(collision (hp.re_ne (hs (ht hx)) (hs (ht hy)) hne)).mpr he,sub_self])
    rw [hf,zero_mul,add_zero]
    exact mul_ne_zero (at_active hp hs (ht hx) (ht hy) hne he) (pow_ne_zero _ hw)
  intro z hz hne'
  by_cases h : z ∈ S
  · rw [factor_zero (mem_erase.mpr ⟨hne',h⟩),mul_zero,zero_mul,map_zero,eval_zero]
  have hw' : (Jet.weight P z).eval t = 0 := by
    by_contra hh
    exact h (ht ((active_iff hp).mpr ⟨hz,hh⟩))
  simp only [pow_zero,one_mul,derivative_mul,derivative_pow,eval_add,eval_mul,eval_pow,hw']
  norm_num

theorem removed (hp : Regular P) (hs : activeSet P t = S)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (ht : slope x y = t) :
    (derivative (mix P (S.erase x) 0)).eval t ≠ 0 := by
  subst S
  exact forced hp sdiff_subset (Subset.refl _) hx hy hne ht

end Bary

end Directions
