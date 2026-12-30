module

public import Lift30.Background.Results.JamisonBorderOrders

/-!
# Consecutive labels when the direction set is a full polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem first_root (hN : 3≤N) : base N∈roots N :=
  (mem_roots (by omega)).mpr (base_prim (by omega)).pow_eq_one

theorem root_nearest (hN : 3≤N) (hz : z∈roots N) (he : z≠1) :
    z.re≤(base N).re := by
  have hn : 0<N := by omega
  obtain ⟨i,hi,hh⟩ := base_repr hn ((mem_roots hn).mp hz)
  have hp : 1≤ i := by
    by_contra hb
    have ha : i=0 := by omega
    simp [ha,he] at hh
  have hu := base_unit hn i
  have hr : z.re=(base N^i).re := (cos_iff (roots_unit hn hz) hu).mpr hh
  have h₁ : (1:ℝ)≤ i := by exact_mod_cast hp
  have h₂ : 2*(i:ℝ)≤N := by exact_mod_cast hi
  have h₃ : (0:ℝ)<N := by exact_mod_cast hn
  rw [hr,←cos_angle hu,base_angle hn hi,←pow_one (base N),←cos_angle (base_unit hn 1),
    base_angle hn (by omega),Nat.cast_one]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · rw [div_le_iff₀ h₃]
    nlinarith [Real.pi_pos]
  apply div_le_div_of_nonneg_right _ h₃.le
  nlinarith [Real.pi_pos]

theorem base_close (hN : 3≤N) (hr : A⊆roots N) (hs : s∈A) (ht : s*base N∈A) :
    Near A s (s*base N) := by
  have hn : 0<N := by omega
  have hu : UnitSet A := fun _ hx => roots_unit hn (hr hx)
  have hz := unit_ne (hu _ hs)
  have hne : s≠s*base N := fun h => (base_prim hn).ne_one (by omega)
    (mul_left_cancel₀ hz (by rw [←h,mul_one]))
  apply near_of_max hu hs ht hne
  intro z hx he
  rw [mul_div_cancel_left₀ _ hz]
  exact root_nearest hN (Rim.div_root hn (hr hx) (hr hs)) (by
    rw [Ne,div_eq_one_iff_eq hz];exact he)

theorem consecutive_root (hN : 3≤N) (hs : s∈roots N) (ht : t∈roots N)
    (h : Near (roots N) s t) : t/s=base N ∨ t/s=(base N)⁻¹ := by
  have hn : 0<N := by omega
  have hu : UnitSet (roots N) := fun _ hx => roots_unit hn hx
  have hz := unit_ne (hu _ hs)
  have hh := first_root hN
  have hne : s*base N≠s := fun e => (base_prim hn).ne_one (by omega)
    (mul_left_cancel₀ hz (by rw [e,mul_one]))
  have hv := h.bound_real hu hs ht (mul_mem_roots hn hs hh) hne
    (mul_mem_roots hn hs (inv_mem_roots hn hh))
    (by rw [mul_div_cancel_left₀ _ hz,mul_div_cancel_left₀ _ hz,conj_unit (hu _ hh)])
  rw [mul_div_cancel_left₀ _ hz] at hv
  have hr := Rim.div_root hn ht hs
  exact (cos_iff (hu _ hr) (hu _ hh)).mp
    (le_antisymm (root_nearest hN hr (by rw [Ne,div_eq_one_iff_eq hz];exact h.1.symm)) hv)

end Turn.Margin

end Directions
