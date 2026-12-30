module

public import Addenda.Configurations.OddSpanRoot

/-!
# The unbroken even powers give the sharp angular window
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

theorem even_mem (hw : ‖w‖=1) (hg : w^2=g) (hl : 2≤l) (he : Even l) (hi : i≤l) (hv : i%2=0) :
    w^(l+2)*conj (w^i) ∈ Shapes.tile g g l := by
  rw [←backward_pow hw (by omega)]
  rw [Nat.even_iff] at he
  refine mem_tile.mpr ⟨(l-i)/2,by omega,?_⟩
  rw [←pow_succ',←hg,←pow_mul,show 2*((l-i)/2+1)=l+2-i by omega]

theorem evens_force (hw : ‖w‖=1) (ha : 0<angle w) (hb : angle w<pi) (he : Even l)
    (h : ∀ i≤l,i%2=0 → w.re<(w^i).re) :
    ((l+1:ℕ):ℝ)*(pi-angle w)<pi := by
  let α := pi-angle w
  have hp : 0<α := sub_pos.mpr hb
  have hα : α<pi := sub_lt_self _ ha
  have h₁ : w.re= -Real.cos α := by
    rw [show α=pi-angle w from rfl,Real.cos_pi_sub,neg_neg,cos_angle hw]
  have h₄ : (l:ℝ)*α+α<pi := by
    apply alternating_bound hp le_rfl hα
    intro i hi hh
    rw [Nat.even_iff] at he
    have hv := h i hi (by omega)
    rw [h₁,even_value hw (by omega)] at hv
    change -Real.cos α<Real.cos (i*α) at hv
    linarith
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact h₄

theorem Mark.window (o : Mark A g c q m N)
    (hw : ‖w‖=1) (hd : Distinct w 3) (hg : w^2=g) (hc : w^k=c)
    (hk : 3≤k) (hr : l=k+2*q-3) (he : Even l)
    (hv : DoubleArc.ends g c (q+1) q=Shapes.tile g g l) :
    ((l+1:ℕ):ℝ)*(pi-angle w)<pi := by
  have hq := o.rows.short
  obtain ⟨ha,hb⟩ := hd.range hw le_rfl
  let x := w^(l+2)
  have hz := pow_ne_zero (l+2) (unit_ne hw)
  have h₁ : c*g^q=x*w := by
    dsimp [x]
    rw [←hc,←hg,←pow_mul,←pow_add,←pow_succ,show k+2*q=l+2+1 by omega]
  have h₂ : c*g^(q-1)=x*conj w := by
    dsimp [x]
    rw [←hc,←hg,←pow_mul,←pow_add]
    simpa only [pow_one,show l+2-1=k+2*(q-1) by omega] using
      (backward_pow hw (i:=1) (k:=l+2) (by omega))
  have ht : w≠conj w := by
    simpa only [pow_one] using hd.conj_ne hw (i:=1) (j:=1) (by omega) (by omega)
  have hm : ∀ i≤l,i%2=0 → x*conj (w^i)∈DoubleArc.ends g c (q+1) q :=
    fun i hi hh => by rw [hv];exact even_mem hw hg (by omega) he hi hh
  have hu : DoubleArc.ends g c (q+1) q⊆products A := by rw [o.rows.labels,regroup];exact subset_union_left ..
  have hx : x∈products A := hu (by simpa using hm 0 (by omega) rfl)
  have hs : c*g^(q-1)∈Shapes.tile g c (q+1+q-1) := mem_tile.mpr ⟨_,by omega,rfl⟩
  have ht' : c*g^q∈Shapes.tile g c (q+1+q-1) := mem_tile.mpr ⟨_,by omega,rfl⟩
  have hn := o.rows.near.reverse (prod_unit o.rows.unit) (o.rows.mixed hs) (o.rows.mixed ht')
  rw [h₁,h₂,symmetric_near (prod_unit o.rows.unit) hx hw ht] at hn
  rw [h₁] at ht'
  rw [h₂] at hs
  refine evens_force hw ha hb he ?_
  intro i hi hh
  have hu' := hm i hi hh
  have h' := hn _ (hu hu') (fun e => disjoint_left.mp o.outside hu' (e.symm ▸ ht'))
    (fun e => disjoint_left.mp o.outside hu' (e.symm ▸ hs))
  simpa only [mul_div_cancel_left₀ _ (show x≠0 from hz),conj_re] using h'

end Turn.Span

end Directions
