module

public import Directions.Conic.CompassBound

/-!
# The extra endpoint in the odd case cannot intrude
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

theorem positive_arc (hg : ‖g‖=1) (ha : 0<angle g)
    (hh : (k:ℝ)*angle g<pi) (hi : 1≤ i) (hl : i≤k) :
    (g^i).re≤g.re := by
  rw [pow_real hg,←cos_angle hg]
  have hi' : (1:ℝ)≤ i := by exact_mod_cast hi
  have hl' : (i:ℝ)≤k := by exact_mod_cast hl
  apply Real.cos_le_cos_of_nonneg_of_le_pi ha.le
  · exact (mul_le_mul_of_nonneg_right hl' ha.le).trans hh.le
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hi' ha.le

theorem negative_arc (hg : ‖g‖=1) (ha : 0<angle g)
    (hh : (k:ℝ)*angle g<pi) (hl : i<k) :
    -(g^i).re≤g.re := by
  rw [pow_real hg,←cos_angle hg,neg_le,←Real.cos_pi_sub]
  have hl' : (i:ℝ)+1≤k := by exact_mod_cast hl
  have hv := (mul_le_mul_of_nonneg_right hl' ha.le).trans hh.le
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

theorem double_compare (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1))
    (hp : p=(n+1)/2) (hh : ((p-1:ℕ):ℝ)*angle g<pi) (hz : z∈products (doubleArc g n))
    (he : z≠-g^(p-1)) : (z/(-g^(p-1))).re≤g.re := by
  have hc := pow_ne_zero (p-1) (unit_ne hg)
  obtain ⟨ha,-⟩ := hd.weaken.range hg (by omega)
  rcases (paired_list hn hg hd).mp hz with ⟨r,hr,hl,rfl⟩|⟨r,hr,rfl⟩
  · obtain ⟨i,hi,h|h⟩ := strip_cover (r:=r) (k:=p-1) (l:=p-2) hg (by omega) (by omega)
    · rw [h,div_neg_eq_neg_div,mul_div_cancel_left₀ _ hc,neg_re]
      exact negative_arc hg ha hh (by omega)
    rw [h,div_neg_eq_neg_div,mul_div_cancel_left₀ _ hc,neg_re,conj_re]
    exact negative_arc hg ha hh (by omega)
  obtain ⟨i,hi,h⟩ := strip_cover (r:=r) (k:=p-1) (l:=p-1) hg (by omega) (by omega)
  have hv : 1≤ i := by
    by_contra ht
    have hi' : i=0 := by omega
    apply he
    rcases h with h|h <;> simp [hi'] at h <;> rw [h]
  have hx := positive_arc hg ha hh hv hi
  rcases h with h|h
  · rw [neg_div_neg_eq,h,mul_div_cancel_left₀ _ hc];exact hx
  rw [neg_div_neg_eq,h,mul_div_cancel_left₀ _ hc,conj_re];exact hx

end Turn.Shapes

end Directions
