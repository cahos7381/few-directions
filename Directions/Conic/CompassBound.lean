module

public import Directions.Conic.CompassBoth

/-!
# Necessary angular window for the paired run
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

open Real (pi)
variable {α β δ : ℝ}

theorem double_pos (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1))
    (hr : 0≤g.re) : 0<g.re := by
  refine lt_of_le_of_ne hr ?_
  intro he
  have hh : conj g= -g := Complex.ext (by rw [conj_re,neg_re,←he,neg_zero]) (conj_im g)
  have ht := unit_conj hg
  rw [hh,mul_neg,←pow_two,neg_eq_iff_eq_neg] at ht
  apply hd 2 (by omega) (by omega)
  rw [ht,neg_sq,one_pow]

theorem double_bound (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1))
    (hp : p=(n+1)/2) (hr : 0≤g.re) (h : Attained (doubleArc g n) 2) :
    ((p-1:ℕ):ℝ)*angle g<pi := by
  obtain ⟨ha,hb⟩ := hd.weaken.range hg (by omega)
  have ht := double_pos hn hg hd hr
  rw [←cos_angle hg,←Real.cos_pi_div_two] at ht
  have h₂ : 2*angle g<pi := by
    have := (cos_order ha.le hb.le (by positivity) (by linarith [Real.pi_pos])).mp ht
    linarith
  have hh := narrow_bound hg ha h₂ (by omega) (double_narrow hn hg hd hp hr h)
  rwa [show ((p-2:ℕ):ℝ)+1=((p-1:ℕ):ℝ) by exact_mod_cast (show p-2+1=p-1 by omega)] at hh

end Turn.Shapes

end Directions
