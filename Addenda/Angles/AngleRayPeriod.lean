module

public import Addenda.Angles.AngleRayWeak

/-!
# Vanishing period forces all coordinates to vanish
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleRay

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}
open AngleGrid

variable {f : Fin (n+1) → ℝ} {z p : Fin (n+1) → ℤ}

def compatible (f : Fin (n+1) → ℝ) (z : Fin (n+1) → ℤ) :=
  ∀ i∈rows n,0≤up i ⬝ᵥ scaleVec f → 0≤up i ⬝ᵥ up z

theorem compatible.cost (h : compatible f z) : 0≤z 0 := by
  have ht := h _ (axis_row 0)
  rw [up_single,single_dotProduct,single_dotProduct,scale_zero,one_mul,one_mul] at ht
  have hv : 0≤(z 0:ℝ) := ht zero_le_one
  exact_mod_cast hv

theorem compatible.bounds (h : compatible f z) (hf : normalized 0 f) (i : Fin (n+1)) :
    0≤readout z i ∧ readout z i≤z 0 := by
  obtain ⟨hi,hj⟩ := hf.2 i
  have h₁ := h _ (comparison_mem (i:=0) (j:=0) (k':=i) (l:=0) (t:=0) (by norm_num))
  have h₂ := h _ (comparison_mem (i:=i) (j:=0) (k':=0) (l:=0) (t:=1) (by norm_num))
  simp only [comparison_read,scale_zero,scale_get,read_get,hf.1,
    sub_zero,zero_add,Int.cast_zero,Int.cast_one,zero_mul,one_mul,add_zero,
    show readout z 0=0 by simp [readout]] at h₁ h₂
  have h₃ : 0≤(readout z i:ℝ) := h₁ hi
  have h₄ : (readout z i:ℝ)≤(z 0:ℝ) := h₂ hj.le
  exact ⟨by exact_mod_cast h₃,by exact_mod_cast h₄⟩

theorem compatible.positive (h : compatible f z) (hf : normalized 0 f)
    (hp : 0<up p ⬝ᵥ up z) : 0<z 0 := by
  rcases h.cost.eq_or_lt with hn|hn
  · have hz : up z=0 := by
      ext i
      by_cases hi : i=0
      · simp [up,hi,←hn]
      have hh := h.bounds hf i
      rw [readout,ite_eq_right hi] at hh
      simp [up,show z i=0 by omega]
    rw [hz,dotProduct_zero] at hp
    exact (lt_irrefl _ hp).elim
  exact hn

theorem direction (hf : normalized 0 f) (hp : 0<up p ⬝ᵥ scaleVec f) :
    ∃ z : Fin (n+1) → ℤ, 0<z 0 ∧ z 0≤(2:ℤ)^n ∧ 0<up p ⬝ᵥ up z ∧ compatible f z := by
  obtain ⟨z,hz,hz',h⟩ := weak hp
  exact ⟨z,compatible.positive h hf hz',(le_abs_self _).trans hz,hz',h⟩

end AngleRay

end Directions
