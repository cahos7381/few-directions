module

public import Addenda.Angles.AngleGridRead

/-!
# A bounded common denominator preserves every four-point comparison through two turns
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

def comparisons (x y : ι → ℝ) :=
  ∀ i j k l (t : ℤ), |t|≤2 → (x i+x j≤x k+x l+t ↔ y i+y j≤y k+y l+t)

def fractions (N : ℕ) (z : ι → ℤ) (i : ι) : ℝ := (z i:ℝ)/N

def scaleVec (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  if i=0 then (1:ℝ) else x i-x 0

def readout (z : Fin (n+1) → ℤ) (i : Fin (n+1)) := if i=0 then (0:ℤ) else z i

theorem scale_zero (x : Fin (n+1) → ℝ) : scaleVec x 0=1 := by simp [scaleVec]

theorem scale_get (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    atPoint (scaleVec x) i=x i-x 0 := by
  by_cases h : i=0 <;> simp [atPoint,scaleVec,h]

theorem read_get (z : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    atPoint (up z) i=(readout z i:ℝ) := by
  by_cases h : i=0 <;> simp [atPoint,readout,up,h]

theorem get_denominator (x : Fin (n+1) → ℝ) (z : Fin (n+1) → ℤ)
    (h : ∀ r∈rows n,0≤up r ⬝ᵥ scaleVec x ↔ 0≤up r ⬝ᵥ up z) : 0<z 0 := by
  have hh := h _ (signed_row (axis_row 0))
  simp only [up_neg,neg_dotProduct,up_single,single_dotProduct,one_mul,scale_zero] at hh
  have he : 0<(z 0:ℝ) := by
    have h' := mt hh.mpr (by norm_num)
    change ¬0≤ -(z 0:ℝ) at h'
    linarith
  exact_mod_cast he

theorem transfer (x : Fin (n+1) → ℝ) :
    ∃ N : ℕ,0<N ∧ N≤(n+1)*2^n ∧
      ∃ z : Fin (n+1) → ℤ, z 0=0 ∧ comparisons x (fractions N z) := by
  obtain ⟨z,hz,hh⟩ := signs (scaleVec x)
  have hp := get_denominator x z hh
  have hn : 0<(z 0:ℝ) := by exact_mod_cast hp
  have hu : (z 0).toNat≤(n+1)*2^n := by
    have ht : ((z 0).toNat:ℤ)≤((n:ℤ)+1)*2^n := by
      rw [Int.toNat_of_nonneg hp.le];rwa [abs_of_pos hp] at hz
    exact_mod_cast ht
  refine ⟨(z 0).toNat,by omega,hu,readout z,by simp [readout],?_⟩
  intro i j k l t ht
  have hv := hh _ (comparison_mem (i:=i) (j:=j) (k':=k) (l:=l) ht)
  rw [comparison_read,comparison_read] at hv
  simp only [scale_get,scale_zero,read_get,mul_one] at hv
  change _ ↔ _ ≤ _ + (t:ℝ)*(z 0:ℝ) at hv
  simp only [fractions,show ((z 0).toNat:ℝ)=(z 0:ℝ) by exact_mod_cast (Int.toNat_of_nonneg hp.le)]
  rw [←add_div,←add_div,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  constructor
  · intro h;apply hv.mp;linarith
  intro h;have := hv.mpr h;linarith

end AngleGrid

end Directions
