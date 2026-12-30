module

public import Addenda.Angles.AngleFlatSpan

/-!
# The integer height of an affine flat divides each nonsingular completion determinant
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

def integral (P : Finset (Fin n → ℤ)) (x : Fin n → ℝ) :=
  ∀ p∈P,∃ a : ℤ,up p ⬝ᵥ x=a

def solution (P : Finset (Fin n → ℤ)) (x : Fin n → ℝ) (N : ℕ) (z : Fin n → ℤ) :=
  ∀ p∈P,up p ⬝ᵥ (up z-(N:ℝ) • x)=0

theorem cramer_data (ha : full P A s) (hx : integral P x) :
    ∃ z : Fin n → ℤ,∀ i∈s,up (A i) ⬝ᵥ up z=(A.det:ℝ)*(up (A i) ⬝ᵥ x) := by
  have ht (i : Fin n) : ∃ a : ℤ,i∈s → up (A i) ⬝ᵥ x=a := by
    by_cases hi : i∈s
    · obtain ⟨a,h⟩ := hx _ (ha.1.2.1 _ hi)
      exact ⟨a,fun _ => h⟩
    exact ⟨0,fun h => False.elim (hi h)⟩
  choose b hb using ht
  refine ⟨A.cramer b,fun i hi => ?_⟩
  rw [dot_up,hb i hi,←Int.cast_mul]
  exact congrArg (Int.cast (R:=ℝ)) (congrFun (mulVec_cramer A b) i)

theorem full.solution (ha : full P A s) (hx : integral P x) :
    ∃ z,AngleFlat.solution P x A.det.natAbs z := by
  obtain ⟨v,hv⟩ := cramer_data ha hx
  have he : (A.det.natAbs:ℝ)=|(A.det:ℝ)| := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rcases ha.1.1.lt_or_gt with h|h
  · refine ⟨-v,fun p hp => ha.detect ?_ hp⟩
    intro i hi
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,he,abs_of_neg (by exact_mod_cast h),
      up_neg,dotProduct_neg,hv i hi]
    ring
  refine ⟨v,fun p hp => ha.detect ?_ hp⟩
  intro i hi
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,he,abs_of_pos (by exact_mod_cast h),
    hv i hi,sub_self]

end AngleFlat

end Directions
