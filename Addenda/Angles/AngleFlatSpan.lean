module

public import Addenda.Angles.AngleFlatFrame

/-!
# Replacement minors vanish outside the chosen independent equations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {n m r d N M : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {p q z : Fin n → ℤ} {s : Finset (Fin n)} {i j : Fin n}
  {P : Finset (Fin n → ℤ)} {x y : Fin n → ℝ}

theorem full.outside (ha : full P A s) (hi : i∉s) (hp : p∈P) :
    (A.updateRow i p).det=0 := by
  by_contra he
  have hb : frame P (A.updateRow i p) (insert i s) := by
    refine ⟨he,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rwa [updateRow_self]
      have hn : j≠i := fun he => hi (he ▸ h)
      rw [updateRow_ne hn]
      exact ha.1.2.1 _ h
    intro j hj
    obtain ⟨hn,ht⟩ := not_or.mp (mt mem_insert.mpr hj)
    rw [updateRow_ne hn]
    exact ha.1.2.2 _ ht
  have := hb.le
  rw [card_insert_of_notMem hi,ha.2] at this
  omega

theorem cast_det (A : Matrix (Fin n) (Fin n) ℤ) : (extend A).det=(A.det:ℝ) :=
  (Int.cast_det A).symm

theorem cast_row (A : Matrix (Fin n) (Fin n) ℤ) (p : Fin n → ℤ) (i : Fin n) :
    (extend A).updateRow i (up p)=extend (A.updateRow i p) := by
  ext j k
  simp only [extend,Matrix.updateRow_apply,map_apply,up]
  split <;> rfl

theorem full.detect (ha : full P A s) (hy : ∀ i∈s,up (A i) ⬝ᵥ y=0)
    (hp : p∈P) : up p ⬝ᵥ y=0 := by
  have hn : (extend A).det≠0 := by rw [cast_det];exact_mod_cast ha.1.1
  apply (mul_eq_zero.mp (show (extend A).det*(up p ⬝ᵥ y)=0 from ?_)).resolve_left hn
  rw [det_expansion]
  apply sum_eq_zero
  intro i _
  by_cases hi : i∈s
  · exact mul_eq_zero_of_right _ (hy _ hi)
  rw [cast_row,cast_det,ha.outside hi hp,Int.cast_zero,zero_mul]

theorem full.cost (ha : full P A s) (hp : ∀ p∈P,band p) : |A.det|≤(2:ℤ)^rank P := by
  rw [←ha.2]
  exact mixed_det s (fun i hi => hp _ (ha.1.2.1 _ hi)) ha.1.2.2

end AngleFlat

end Directions
