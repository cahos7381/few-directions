module

public import Addenda.Angles.AngleGridForms

/-!
# Angle differences as incidence rows with a full turn in column zero
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}

theorem up_add (x y : Fin n → ℤ) : up (x+y)=up x+up y := by ext; simp [up]
theorem up_sub (x y : Fin n → ℤ) : up (x-y)=up x-up y := by ext; simp [up]
theorem up_coord (i : Fin n) (a : ℤ) : up (Pi.single i a)=Pi.single i a := by
  ext j
  by_cases h : j=i <;> simp [up,h]

variable {i j k' l : Fin (n+1)}

def loc (i : Fin (n+1)) : Fin (n+1) → ℤ := if i=0 then 0 else Pi.single i 1

def atPoint (x : Fin (n+1) → ℝ) (i : Fin (n+1)) := if i=0 then 0 else x i

theorem loc_at (i : Fin (n+1)) (x : Fin (n+1) → ℝ) : up (loc i) ⬝ᵥ x=atPoint x i := by
  unfold loc atPoint
  split
  · rw [show up (0 : Fin (n+1) → ℤ)=0 by ext;simp [up],zero_dotProduct]
  rw [up_single,single_dotProduct,one_mul]

theorem loc_zero (i : Fin (n+1)) : loc i 0=0 := by
  unfold loc;split_ifs with h
  · rfl
  exact Pi.single_eq_of_ne (Ne.symm h) _

theorem loc_spike (i : Fin (n+1)) : spike (loc i ∘ Fin.succ) := by
  unfold loc;split_ifs
  · exact spike_zero
  exact spike_single _

def comparison (i j k l : Fin (n+1)) (t : ℤ) :=
  (loc k-loc i)+(loc l-loc j)+Pi.single 0 t

theorem comparison_mem {t : ℤ} (ht : |t|≤2) : comparison i j k' l t∈rows n := by
  apply good_row
  · refine ⟨_,_,⟨_,_,loc_spike k',loc_spike i,rfl⟩,⟨_,_,loc_spike l,loc_spike j,rfl⟩,?_⟩
    ext a
    simp [comparison]
  simpa [comparison,loc_zero] using ht

theorem comparison_read (x : Fin (n+1) → ℝ) (t : ℤ) :
    0≤up (comparison i j k' l t) ⬝ᵥ x ↔
      atPoint x i + atPoint x j ≤ atPoint x k' + atPoint x l + (t:ℝ)*x 0 := by
  simp only [comparison,up_add,up_sub,up_coord,add_dotProduct,sub_dotProduct,
    single_dotProduct,loc_at]
  constructor <;> intro h <;> linarith

end AngleGrid

end Directions
