module

public import Addenda.Configurations.Bands28Grid

/-!
# Unique extremizer and stability in the original coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

variable {D : Finset ℂ}

theorem grid_info (hk : 0<k) (hh : 0<h) :
    UnitSet (grid k h) ∧ Exact (grid k h) h ∧ (grid k h).card=(2*k-1)*h := by
  obtain ⟨T,ht,hs,he⟩ := grid_shift hk hh (c:=1) norm_one
  rw [shift_one] at he
  obtain ⟨a,ha,ha'⟩ := hs
  have hr : RigidChoice T := by rw [ha'];exact rigid_shift (unit_ne ha) (standard_info hk).2.1
  have hc : T.card=2*k-1 := by
    have hi := (standard_info hk).2.2
    rw [ha',shift_size (unit_ne ha)]
    unfold standard at hi
    omega
  exact ⟨fun _ hz => roots_unit (Nat.mul_pos (by omega : 0<2*k) hh) (mem_sdiff.mp hz).1,
    by rw [he];exact palette_exact hh ht hr,by rw [he,palette_size hh ht,hc]⟩

theorem direction_finite (hd : UnitSet D) (hh : 0<h) (he : Exact D h)
    (hm : D.card=m*h) (hm' : 0<m) (hn : large n m) (hw : m*h+7≤2*n) :
    (realizations D n).Finite := by
  obtain ⟨T,ht,hr,hd',hc⟩ := quotient_label hd hh he (by rw [hm];exact Nat.mul_pos hm' hh)
  obtain rfl : m=T.card := Nat.mul_right_cancel hh (hm.symm.trans hc)
  rw [hd']
  exact fibre_finite ht hr hh hn hw

theorem direction_max (hd : UnitSet D) (hh : 0<h) (he : Exact D h)
    (hm : D.card=(2*k-1)*h) (hk : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) :
    (realizations D n).ncard≤(realizations (grid k h) n).ncard ∧
    ((realizations D n).ncard=(realizations (grid k h) n).ncard ↔ GridForm D k h) := by
  have hp : 0<k := by omega
  obtain ⟨T,ht,hr,hd',hc⟩ := quotient_label hd hh he (by
    rw [hm];exact Nat.mul_pos (by omega) hh)
  have hq := Nat.mul_right_cancel hh (hm.symm.trans hc)
  rw [grid_realizations hp hh,hd',grid_iff hp hh ht]
  exact ambiguity ht hr hh (by omega) hk hn hw hl

theorem direction_gap (hd : UnitSet D) (hh : 0<h) (he : Exact D h)
    (hm : D.card=(2*k-1)*h) (hk : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) (hs : ¬GridForm D k h) :
    (realizations D n).ncard * 2^(k-k/3-9) < (realizations (grid k h) n).ncard := by
  have hp : 0<k := by omega
  obtain ⟨T,ht,hr,hd',hc⟩ := quotient_label hd hh he (by
    rw [hm];exact Nat.mul_pos (by omega) hh)
  have hq := Nat.mul_right_cancel hh (hm.symm.trans hc)
  rw [hd',grid_iff hp hh ht] at hs
  rw [grid_realizations hp hh,hd']
  exact ambiguity_gap ht hr hh (by omega) hk hn hw hl hs

end Bands
end Directions
