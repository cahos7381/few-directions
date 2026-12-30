module

public import Lift30.Background.Rigidity.CloseDepthBreaks

/-!
# An angular comparison for a pair of neighbouring directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin


theorem index_order (hN : 0<N) (hi : 2*i≤N) (hj : 2*j≤N)
    (he : (Margin.base N^j).re≤(Margin.base N^i).re) : i≤j := by
  by_contra! h
  have h₁ : (j:ℝ)≤ i := by exact_mod_cast h.le
  have h₂ : 2*(i:ℝ)≤N := by exact_mod_cast hi
  have h₃ : (0:ℝ)<N := by exact_mod_cast hN
  have hm : (Margin.base N^i).re≤(Margin.base N^j).re := by
    rw [←cos_angle (base_unit hN i),←cos_angle (base_unit hN j),base_angle hN hi,base_angle hN hj]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ h₃]
      nlinarith [Real.pi_pos]
    apply div_le_div_of_nonneg_right _ h₃.le
    nlinarith [Real.pi_pos]
  exact h.ne' (same_index hN hi hj (le_antisymm hm he))

theorem near_index (hN : 0<N) (ha : A⊆roots N) (hs : s∈A) (ht : t∈A)
    (h : Near A s t) (hj : 2*j≤N) (hp : 0<j)
    (hf : s*Margin.base N^j∈A) (hb : s*(Margin.base N^j)⁻¹∈A) :
    ∃ i, 0< i ∧ i≤j ∧ (t/s=Margin.base N^i ∨ t/s=(Margin.base N^i)⁻¹) := by
  have hu : UnitSet A := fun _ hx => roots_unit hN (ha hx)
  have hz := unit_ne (hu _ hs)
  have hne : s*Margin.base N^j≠s := fun e =>
    (base_prim hN).pow_ne_one_of_pos_of_lt hp.ne' (by omega)
      (mul_left_cancel₀ hz (by rw [e,mul_one]))
  have hv := h.bound_real hu hs ht hf hne hb (by
    rw [mul_div_cancel_left₀ _ hz,mul_div_cancel_left₀ _ hz,conj_unit (base_unit hN j)])
  rw [mul_div_cancel_left₀ _ hz] at hv
  have hr := Rim.div_root hN (ha ht) (ha hs)
  obtain ⟨i,hi,he⟩ := base_repr hN ((mem_roots hN).mp hr)
  rw [(cos_iff (roots_unit hN hr) (base_unit hN i)).mpr he] at hv
  refine ⟨i,?_,index_order hN hi hj hv,he⟩
  by_contra! h'
  have : t/s≠1 := by rw [Ne,div_eq_one_iff_eq hz];exact h.1.symm
  simp [show i=0 by omega,this] at he

end Turn.Rim

end Directions
