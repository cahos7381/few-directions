module

public import Lift30.Background.Structure.BorderAngleCross

/-!
# Both angular windows give actual adjacent matchings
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
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem even_witness (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q))
    (hh : (q:ℝ)*angle g<pi) : Certificate (staggered g q) 2 := by
  obtain ⟨o,-⟩ := even_bands hg hq hd
  have ht := o.pos 1 (by omega)
  rw [pow_one] at ht
  have hn := staggered_count hg hq hd
  apply cross_cut (staggered_unit hg) (by omega) o.mid ht (even_close hg hq hd hh)
  have hz := unit_ne hg
  have hc (i j k l : ℕ) := cross_tally (i:=i) (j:=j) (k:=k) (l:=l) (A:=staggered g q) (p:=q) (q:=q) hz (neg_ne_zero.mpr hz)
    hd.weaken (by omega) (by omega) rfl
    (fun i hi j hj => offset_sign hz hd (by omega) (by omega))
  have h₁ := hc (i:=0) (j:=0) (k:=q-1) (l:=q) (by omega) (by omega) (by omega)
  have h₂ := hc (i:=1) (j:=1) (k:=q) (l:=q-1) (by omega) (by omega) (by omega)
  rw [neg_mul,←pow_succ',Nat.sub_add_cancel (by omega)] at h₁
  rw [neg_mul,mul_comm g,←neg_mul] at h₂
  omega

theorem odd_witness (hw : ‖w‖=1) (hq : 3≤q) (hd : Distinct w (4*q+1))
    (hh : ((2*q+1:ℕ):ℝ)*(pi-angle w)<pi) : Certificate (punctured w q) 2 := by
  have hn := missing_count hw (by omega) hd
  refine cross_cut (punctured_unit hw) (by omega)
    ((odd_list hw hq hd).mpr ⟨2*q+3,by omega,by omega,rfl⟩)
    ((odd_list hw hq hd).mpr ⟨2*q+1,by omega,by omega,rfl⟩) ((odd_window hw hq hd).mpr hh) ?_
  have hz := unit_ne hw
  have hf : Distinct (w^2) (q+1) := by
    intro i hi hl
    rw [←pow_mul]
    exact hd _ (by omega) (by omega)
  have hs (i : ℕ) (hi : i<q+1) (j : ℕ) (hj : j<q) : (w^2)^i≠w^3*(w^2)^j := by
    rw [←pow_mul,←pow_mul,←pow_add]
    intro he
    have := hd.inj hz (by omega) (by omega) he
    omega
  have hc (i j k l : ℕ) := cross_tally (i:=i) (j:=j) (k:=k) (l:=l) (A:=punctured w q) (pow_ne_zero _ hz) (pow_ne_zero _ hz)
    hf le_rfl (by omega : q≤q+1) rfl hs
  have h₁ := hc (i:=1) (j:=0) (k:=q) (l:=q) (by omega) (by omega) (by omega)
  have h₂ := hc (i:=0) (j:=0) (k:=q-1) (l:=q) (by omega) (by omega) (by omega)
  rw [←pow_mul,←pow_add,show 3+2*q=2*q+3 by omega] at h₁
  rw [←pow_mul,←pow_add,show 3+2*(q-1)=2*q+1 by omega] at h₂
  omega

end Turn.Margin

end Directions
