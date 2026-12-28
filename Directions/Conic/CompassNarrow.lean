module

public import Directions.Conic.CompassCenter

/-!
# An upper bound from competitors of both signs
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


theorem Band.other (o : Band A c g k) (o' : Band A (-c) g k)
    (hd : Distinct (g^2) n) (hn : k+1<n) (h : Near A c t)
    (ht : t∈A) (hr : (t/c).re≤g.re) : Narrow g k := by
  intro i hi hl
  have he := o.dominates h ht (by omega : 1≤ i) hl
  have hne : -(c*g^i)≠c := by
    intro hv
    have hh : g^i=-1*g^0 := by
      rw [pow_zero,mul_one]
      apply mul_left_cancel₀ o.nz
      rw [mul_neg_one,←neg_eq_iff_eq_neg];exact hv
    exact hd.sign (unit_ne o.gen) (by omega) (by omega) hh
  have hh : -(g^i).re≤(t/c).re := by
    have hx := o'.pos i hl
    have hy := o'.neg i hl
    rw [neg_mul] at hx hy
    have hh := h.bound_real o.unit o.mid ht hx hne hy (by
      rw [neg_div,neg_div,mul_div_cancel_left₀ _ o.nz,mul_div_cancel_left₀ _ o.nz,map_neg])
    rwa [neg_div,mul_div_cancel_left₀ _ o.nz,neg_re] at hh
  have hw : |(g^i).re|≤g.re := abs_le.mpr ⟨by linarith,by linarith⟩
  have hv : 0≤g.re := (abs_nonneg _).trans hw
  have ha := hd.abs_ne o.gen (i:=i) (j:=1) (by omega) (by omega)
  rw [pow_one,abs_of_nonneg hv] at ha
  exact lt_of_le_of_ne hw ha

theorem Both.narrow (o : Band A c g k) (o' : Band A (-c) g k)
    (hd : Distinct (g^2) n) (hn : k+1<n) (h : Near A s t) (hb : Both c g s t)
    (hr : 0≤g.re) (hk : 1≤k) : Narrow g k := by
  have ht := hb.2.elim (o.mem_wing hk) (o'.mem_wing hk)
  have hu := hb.upper o.nz hr
  rcases hb.1 with rfl|rfl
  · exact o.other o' hd hn h ht hu
  exact o'.other (by rw [neg_neg];exact o) hd hn h ht hu

end Turn.Shapes

end Directions
