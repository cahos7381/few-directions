/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramAxes
public import Lift30.Thresholds.TipField
/-!
# A field test for all sparse stacks, including two-point layers
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}


theorem adm_of_axes (hr : 4≤h) (hw : IsPrimitiveRoot w h) (ha : Axes K u w) :
    Admissible K h := by
  refine ⟨hr,w,hw,2*w.re,K.mul_mem (by norm_num) ha.1,?_⟩
  rw [Complex.inv_eq_conj (roots_unit (by omega : 0<h)
    ((mem_roots (by omega)).mpr hw.pow_eq_one)),Complex.add_conj]

theorem pure_small (hu : UnitSet P) (hp : Over K P) (hn : 5≤P.card)
    (hc : Corona.classes P≤1) (hb : OrderBound K t) : P.card≤t := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<P.card by omega)
  obtain ⟨u,hs⟩ := (real_parts hu hp hn).system hu (by omega)
  have hh := hu _ ha
  have ha' := unit_ne hh
  have hf : ∀ x∈P, Axes K u (x/a) ∧ ∃ m : ℕ, 0<m ∧ (x/a)^m=1 := by
    intro x hx
    have he : Corona.phase x = Corona.phase a := card_le_one_iff.mp hc
      (mem_image_of_mem _ hx) (mem_image_of_mem _ ha)
    obtain ⟨m,hm,hq⟩ := (Corona.phase_eq (hu _ hx) hh).mp he
    exact ⟨hs.ratio _ hx _ ha,m,hm,by rw [div_pow,hq,div_self (pow_ne_zero _ ha')]⟩
  have h₁ : Axes K u 1 := ⟨by simp,0,K.zero_mem,by simp⟩
  obtain ⟨h,_,hv,⟨v,hv',hm⟩,hh'⟩ := Tips.joint_period hs.square (by decide : 0<1)
    IsPrimitiveRoot.one h₁ (·/a) hf
  have ht : P⊆Directions.layer h a := by
    intro x hx
    have he : (x/a)^h=1 := hh' x hx
    rwa [div_pow,div_eq_one_iff_eq (pow_ne_zero _ ha'),←mem_layer hv ha'] at he
  have hi := card_le_card ht
  rw [card_layer hv ha'] at hi
  exact hi.trans (hb _ (adm_of_axes (by omega) hv' hm))

theorem System.product (o : System K u P) (hx : x∈P*P) (hy : y∈P*P) :
    Axes K u (x/y) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
  obtain ⟨c,hc,z,hz,rfl⟩ := mem_mul.mp hy
  rw [mul_div_mul_comm]
  exact Axes.mul o.square (o.ratio _ ha _ hc) (o.ratio _ hb _ hz)

def Compatible (K : IntermediateField ℚ ℝ) (h : ℕ) (g : ℂ) : Prop :=
  ∃ u : ℝ, u≠0 ∧ u^2∈K ∧ Axes K u g ∧ ∀ w∈roots h, Axes K u w

theorem Compatible.bound (o : Compatible K h g) (hb : OrderBound K t) : h≤t := by
  by_cases hh : 4≤h
  · obtain ⟨u,_,_,_,ho⟩ := o
    have hw := Complex.isPrimitiveRoot_exp h (by omega)
    exact hb _ (adm_of_axes hh hw (ho _ ((mem_roots (by omega)).mpr hw.pow_eq_one)))
  have := hb.six
  omega

theorem Compatible.over (o : Compatible K h g) (ha : a≠0) (hs : P⊆stack a g h k) :
    Over K P := by
  obtain ⟨u,hn,hu,hg,ho⟩ := o
  apply axes_frame ha hn
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (hs hx)
  obtain ⟨i,_,w,hw,rfl⟩ := Turn.Petals.mem_layers.mp hv
  rw [mul_div_cancel_left₀ _ ha]
  exact Axes.mul hu (Axes.pow hu hg _) (ho _ hw)

theorem compatible (c : Corona.Cut P a g h k) (hp : Over K P) (hn : 5≤P.card) :
    Compatible K h g := by
  obtain ⟨u,hs⟩ := (real_parts c.unit hp hn).system c.unit (by omega)
  have hh := c.frame.pos
  have hk := c.frame.width
  have h₁ : a^2*g≠0 := mul_ne_zero (pow_ne_zero _ (unit_ne c.frame.anchor))
    (unit_ne c.frame.step)
  have h₂ : a^2*g^2≠0 := mul_ne_zero (pow_ne_zero _ (unit_ne c.frame.anchor))
    (pow_ne_zero _ (unit_ne c.frame.step))
  have h₃ : Directions.layer h (a^2*g) ⊆ P*P := by
    simpa using c.all_except_first (i:=1) (by omega) (by omega)
  have hx : a^2*g∈P*P := h₃ ((mem_layer hh h₁).mpr rfl)
  have hy : a^2*g^2∈P*P := c.all_except_first (i:=2) (by omega) (by omega)
    ((mem_layer hh h₂).mpr rfl)
  refine ⟨u,hs.nonzero,hs.square,?_,?_⟩
  · have he := hs.product hy hx
    rwa [show a^2*g^2=a^2*g*g by ring,mul_div_cancel_left₀ _ h₁] at he
  intro w hw
  have hm : w*(a^2*g)∈P*P := h₃ ((mem_layer hh h₁).mpr
    (by rw [mul_pow,(mem_roots hh).mp hw,one_mul]))
  have := hs.product hm hx
  rwa [mul_div_cancel_right₀ _ h₁] at this

end Directions.BandGap.Lift.Drop.Gram
