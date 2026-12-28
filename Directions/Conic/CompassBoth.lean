module

public import Directions.Conic.CompassChoose

/-!
# A necessary condition from the symmetric core without any endpoint assumption
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem Both.members (o : Band A c g k) (o' : Band A (-c) g k) (hk : 1≤k)
    (h : Both c g s t) : s∈A ∧ t∈A := by
  refine ⟨?_,h.2.elim (o.mem_wing hk) (o'.mem_wing hk)⟩
  rcases h.1 with rfl|rfl
  · exact o.mid
  exact o'.mid

theorem double_narrow (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1))
    (hp : p=(n+1)/2) (hr : 0≤g.re) (h : Attained (doubleArc g n) 2) :
    Narrow g (p-2) := by
  obtain ⟨s,t,hst,hh⟩ := (double_test hn hg hd).mp h
  obtain ⟨o,o'⟩ := double_bands hn hg hd hp
  rcases both_center hn hg hp hst.1 hh with h|h
  · exact Both.narrow o o' hd (by omega) hst h hr (by omega)
  obtain ⟨ht,hs⟩ := Both.members o o' (by omega) h
  exact Both.narrow o o' hd (by omega) (hst.reverse o.unit hs ht) h hr (by omega)
open Real (pi)
variable {α β δ : ℝ}

theorem narrow_bound (hg : ‖g‖=1) (ha : 0<angle g) (hb : 2*angle g<pi)
    (hk : 1≤k) (h : Narrow g k) : ((k:ℝ)+1)*angle g<pi := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k=0
    · subst k;norm_num;linarith
    have hv := ih (by omega) (fun i hi ht => h i hi (by omega))
    have hh := (abs_lt.mp (h (k+1) (by omega) le_rfl)).1
    rw [pow_real hg,←cos_angle hg,←Real.cos_pi_sub,Nat.cast_add,Nat.cast_one] at hh
    have hu := (cos_order (by positivity) hv.le (by linarith) (by linarith)).mp hh
    rw [Nat.cast_add,Nat.cast_one]
    linarith

end Turn.Shapes

end Directions
