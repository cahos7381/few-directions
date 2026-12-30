/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.TipCut
/-!
# Admissible periods and direction fields of the saturated layers
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Tips

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {p c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}


theorem power_one_of_dvd (hd : r∣h) (hz : x^r=1) : x^h=1 := by
  obtain ⟨k,rfl⟩ := hd
  rw [pow_mul,hz,one_pow]

/-- Combine the finitely many relevant torsion orders inside the same real
quadratic coordinates. The ground field need not be a number field. -/
theorem joint_period (hu : u^2∈K) (hr : 0<r) (hw : IsPrimitiveRoot w r) (ha : Axes K u w)
    (f : ℂ → ℂ) (hf : ∀ x∈X, Axes K u (f x) ∧ ∃ m : ℕ, 0<m ∧ (f x)^m=1) :
    ∃ h, r∣h ∧ 0<h ∧ (∃ v, IsPrimitiveRoot v h ∧ Axes K u v) ∧ ∀ x∈X, (f x)^h=1 := by
  induction X using Finset.induction_on with
  | empty => exact ⟨r,dvd_rfl,hr,⟨w,hw,ha⟩,by simp⟩
  | @insert z X _ ih =>
    obtain ⟨h,hd,hh,⟨v,hv,hv'⟩,ht⟩ := ih fun _ hx => hf _ (mem_insert_of_mem hx)
    obtain ⟨hz,m,hm,he⟩ := hf _ (mem_insert_self z X)
    have ho : 0<orderOf (f z) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,he⟩)
    have hroot := hv.pow_mul_pow_lcm (IsPrimitiveRoot.orderOf (f z)) hh.ne' ho.ne'
    refine ⟨_,hd.trans (Nat.dvd_lcm_left ..),Nat.lcm_pos hh ho,
      ⟨_,hroot,Axes.mul hu (Axes.pow hu hv' _) (Axes.pow hu hz _)⟩,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right ..)
    exact power_one_of_dvd (Nat.dvd_lcm_left ..) (ht x hx)

namespace Solid

variable (o : Solid X K r)
include o

theorem ratio_of_dvd (hd : r∣h) (ha : Admissible K h) (hw : IsPrimitiveRoot w h)
    (hx : x∈X) (hy : y∈X) : Axes K w.im (x/y) := by
  have hh : 0<h := by have := ha.1;omega
  obtain ⟨_,v,hv,_⟩ := o.admissible
  obtain ⟨h₁,a,ha',he⟩ := o.ratio hv hx hy
  obtain ⟨_,b,hb,hf⟩ := roots_axes ha hw
    ((mem_roots hh).mpr (power_one_of_dvd hd hv.pow_eq_one))
  exact ⟨h₁,a*b,K.mul_mem ha' hb,by rw [he,hf,mul_assoc]⟩

theorem pure (hc : Corona.classes X≤1) :
    ∃ h a, r∣h ∧ Admissible K h ∧ ‖a‖=1 ∧ X⊆Directions.layer h a := by
  obtain ⟨a,ha⟩ := o.nonempty
  have hu := o.unit _ ha
  have hn := unit_ne hu
  obtain ⟨_,w,hw,_⟩ := o.admissible
  obtain ⟨_,hu',hw'⟩ := axes_primitive o.admissible hw
  have hf : ∀ x∈X, Axes K w.im (x/a) ∧ ∃ m : ℕ, 0<m ∧ (x/a)^m=1 := by
    intro x hx
    have he : Corona.phase x = Corona.phase a := card_le_one_iff.mp hc
      (mem_image_of_mem _ hx) (mem_image_of_mem _ ha)
    obtain ⟨m,hp,hq⟩ := (Corona.phase_eq (o.unit _ hx) hu).mp he
    exact ⟨o.ratio hw hx ha,m,hp,by rw [div_pow,hq,div_self (pow_ne_zero _ hn)]⟩
  obtain ⟨h,hd,hh,⟨v,hv,hv'⟩,hp⟩ := joint_period hu' o.pos hw hw' (·/a) hf
  have ht := Nat.le_of_dvd hh hd
  refine ⟨h,a,hd,⟨by have := o.large;omega,v,hv,2*v.re,K.mul_mem (by norm_num) hv'.1,?_⟩,hu,?_⟩
  · rw [Complex.inv_eq_conj (roots_unit hh ((mem_roots hh).mpr hv.pow_eq_one)),Complex.add_conj]
  intro x hx
  have hr : (x/a)^h=1 := hp x hx
  rwa [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hn),←mem_layer hh hn] at hr

theorem cut_admissible (c : Corona.Cut X a g h k) : Admissible K h := by
  have hl := o.large
  have hf := Nat.le_of_dvd c.frame.pos (o.tip_divisor c)
  have he := c.frame.width
  have hn := mul_ne_zero (pow_ne_zero 2 (unit_ne c.frame.anchor)) (unit_ne c.frame.step)
  refine orbit_admissible (z:=-(a^2*g)) o.over (AffineEquiv.refl ℝ ℂ) (by omega) ?_
  intro w hw
  simp only [AffineEquiv.coe_refl,image_id,o.square,mul_neg]
  apply mem_image_of_mem
  apply c.all_except_first (i:=1) (by omega) (by omega)
  rw [pow_one,mem_layer c.frame.pos hn,mul_pow,(mem_roots c.frame.pos).mp hw,one_mul]

theorem cut_step (c : Corona.Cut X a g h k) : UnitStep K h g := by
  obtain ⟨_,w,hw,_⟩ := o.cut_admissible c
  refine ⟨c.frame.step,c.frame.infinite h c.frame.pos,w,hw,?_⟩
  obtain ⟨x,hx⟩ := card_pos.mp c.tip_pos
  obtain ⟨hx',ht⟩ := mem_inter.mp hx
  have hm : g*x∈Directions.layer h (a*g^1) := by
    rw [pow_one,mem_layer c.frame.pos
      (mul_ne_zero (unit_ne c.frame.anchor) (unit_ne c.frame.step)),
      mul_pow,mul_pow,(mem_layer c.frame.pos (unit_ne c.frame.anchor)).mp ht,mul_comm]
  have hy := o.saturated c (mem_sdiff.mpr
    ⟨mem_stack.mpr ⟨1,c.frame.width,hm⟩,disjoint_left.mp (c.frame.first_disjoint (by decide)) hm⟩)
  have he := o.ratio_of_dvd (o.tip_divisor c) (o.cut_admissible c) hw hy hx'
  rwa [mul_div_cancel_right₀ _ (unit_ne (o.unit _ hx'))] at he

end Solid

end Directions.BandGap.Lift.Drop.Tips
