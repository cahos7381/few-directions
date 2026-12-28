module

public import Directions.Reduction.MaxVolPole

/-!
# Elementary permanent estimates for row perturbations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace MaxVol

open Matrix
open scoped Classical Matrix
variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]
variable {A B C T : Matrix ι ι ℂ} {k : ℕ} {a b ε : ℝ}


theorem bound_rows (A : Matrix ι ι ℂ) :
    ‖A.det‖ ≤ ∏ i, ∑ j, ‖A i j‖ := by
  let f (x : ι → ι) := ∏ i, ‖A i (x i)‖
  let u : Equiv.Perm ι → (ι → ι) := fun σ i => σ i
  have hu : Function.Injective u := fun _ _ h => Equiv.ext (congrFun h)
  rw [← det_transpose, det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ = ∑ x ∈ univ.image u, f x := by
      rw [sum_image hu.injOn]
      apply sum_congr rfl
      intro σ _
      rw [norm_mul, norm_prod]
      have hs : ‖((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (1 : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs]
      rw [zsmul_eq_mul, mul_one] at hs
      rw [hs, one_mul]
      rfl
    _ ≤ ∑ x, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => prod_nonneg fun _ _ => norm_nonneg _
    _ = _ := (Fintype.prod_sum (κ := fun _ : ι => ι) (fun i j => ‖A i j‖)).symm

def Rows {α : Type*} [Fintype α] (A : Matrix ι α ℂ) (a : ℝ) : Prop :=
  ∀ i, (∑ j, ‖A i j‖) ≤ a

def Entries {α : Type*} (A : Matrix ι α ℂ) (a : ℝ) : Prop :=
  ∀ i j, ‖A i j‖ ≤ a

omit [Fintype ι] [DecidableEq ι] in
theorem row_bound {M : Matrix ι κ ℂ} (h : Entries M a) :
    Rows M (Fintype.card κ * a) := by
  intro i
  simpa using sum_le_sum (s := univ) (fun j _ => h i j)

theorem mix_bound (hA : Rows A a) (hB : Rows B b) (s : Finset ι) :
    ‖(mix A B s).det‖ ≤ a ^ s.card * b ^ (Fintype.card ι - s.card) := by
  apply (bound_rows _).trans
  let d := s.piecewise (fun _ => a) (fun _ => b)
  have he : (∏ i, d i) = a ^ s.card * b ^ (Fintype.card ι - s.card) := by
    unfold d
    rw [prod_piecewise, prod_const, prod_const, card_sdiff_of_subset (subset_univ _)]
    simp
  rw [← he]
  apply prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
  intro i _
  by_cases hi : i ∈ s
  · simp only [d, piecewise_eq_of_mem _ _ _ hi]
    simpa [mix, Finset.piecewise, hi] using hA i
  · simp only [d, piecewise_eq_of_notMem _ _ _ hi]
    simpa [mix, Finset.piecewise, hi] using hB i

end MaxVol

end Directions
