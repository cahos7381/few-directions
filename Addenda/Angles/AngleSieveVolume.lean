module

public import Addenda.Angles.AngleSieveSlack

/-!
# Dominating a cone by the sum of a maximum-volume basis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
open Matrix
variable {A : Matrix (Fin n) (Fin n) ℝ} {x y : Fin n → ℝ} {R : ι → Fin n → ℝ}
  {B : Finset ι}

theorem det_expansion (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    A.det * (x ⬝ᵥ y) = ∑ i,(A.updateRow i x).det * (A i ⬝ᵥ y) := by
  have he : (fun i => (A.updateRow i x).det) = x ᵥ* A.adjugate := by
    ext i
    rw [←cramer_transpose_apply,cramer_eq_adjugate_mulVec,←adjugate_transpose,
      mulVec_transpose]
  change _ = (fun i => (A.updateRow i x).det) ⬝ᵥ (A *ᵥ y)
  rw [he,←dotProduct_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,
    dotProduct_smul,smul_eq_mul]

theorem bound_volume (hA : A.det≠0)
    (ht : ∀ i, |(A.updateRow i x).det|≤|A.det|)
    (hy : ∀ i,0≤A i ⬝ᵥ y) :
    x ⬝ᵥ y≤∑ i,A i ⬝ᵥ y := by
  apply le_trans (le_abs_self _)
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hA)
  rw [←abs_mul,det_expansion,Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (hy i)]
  exact mul_le_mul_of_nonneg_right (ht i) (hy i)

theorem maximum_volume (hd : detects B R) :
    ∃ g : Fin n → ι, (∀ i,g i∈B) ∧ ∀ y : Fin n → ℝ, (∀ r∈B,0≤R r ⬝ᵥ y) →
      ∀ r∈B,R r ⬝ᵥ y ≤ ∑ i,R (g i) ⬝ᵥ y := by
  obtain ⟨f,hf,hv⟩ := AngleGrid.select hd
  let S := Fintype.piFinset (fun _ : Fin n => B)
  let D (g : Fin n → ι) := |(Matrix.of (fun i => R (g i))).det|
  have h₀ : f∈S := Fintype.mem_piFinset.mpr hf
  obtain ⟨g,hg,hm⟩ := S.exists_max_image D ⟨f,h₀⟩
  let M := Matrix.of (fun i => R (g i))
  have he : M.det≠0 := abs_pos.mp ((abs_pos.mpr hv).trans_le (hm f h₀))
  have hh := Fintype.mem_piFinset.mp hg
  refine ⟨g,hh,fun y hy r hr => bound_volume (A:=M) he (x:=R r) ?_ (fun i => hy _ (hh i))⟩
  intro i
  let u := Function.update g i r
  have hu : u∈S := by
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases h : j=i
    · simpa [u,h]
    simpa [u,h] using hh j
  have hw : M.updateRow i (R r) = Matrix.of (fun j => R (u j)) := by
    ext j k
    by_cases h : j=i <;> simp [Matrix.updateRow_apply,h,u,M]
  rw [hw]
  exact hm u hu

end AngleSieve

end Directions
