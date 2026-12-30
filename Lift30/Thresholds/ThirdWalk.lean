/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdBalance
/-!
# One-step transfer across the interior angular fibres
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
local notation "φ" => Corona.phase


structure Walk (P A M B : Finset ℂ) (α β : ℝ) (a b x y : ℂ) : Prop
    extends Tight P A M B α β where
  ha : a∈A
  hb : b∈B
  hx : x∈M
  hy : y∈M
  min : ∀ z∈M, φ x≤φ z
  max : ∀ z∈M, φ z≤φ y
  gap : φ x<φ y
  balance : x*y=a*b
  inner : ∃ w∈M, φ x<φ w ∧ φ w<φ y ∧ ∀ z∈M, φ x<φ z → φ w≤φ z

theorem Tight.walk (o : Tight P A M B α β) (t : Thin P h) (hm : 13≤M.card) :
    ∃ a b x y, Walk P A M B α β a b x y := by
  have h₀ := card_pos.mp (show 0<M.card by omega)
  obtain ⟨a,ha⟩ := o.left
  obtain ⟨b,hb⟩ := o.right
  obtain ⟨x,hx,hl⟩ := M.exists_min_image φ h₀
  obtain ⟨z,hz,hr⟩ := M.exists_max_image φ h₀
  have hc : ¬M⊆cell M (φ x) ∪ cell M (φ z) := by
    intro hs
    have := (card_le_card hs).trans (card_union_le _ _)
    have := (t.of_subset o.subM).bound (φ x)
    have := (t.of_subset o.subM).bound (φ z)
    omega
  obtain ⟨u,hu,ht⟩ := not_subset.mp hc
  simp only [mem_union,mem_cell,hu,true_and,not_or] at ht
  have hi := lt_of_le_of_ne (hl _ hu) (Ne.symm ht.1)
  have hj := lt_of_le_of_ne (hr _ hu) ht.2
  let L := M.filter (fun v => φ x<φ v)
  have hv : u∈L := mem_filter.mpr ⟨hu,hi⟩
  obtain ⟨w,hw,hw'⟩ := L.exists_min_image φ ⟨u,hv⟩
  have h₁ := o.central hx hz (hi.trans hj) hl hr
  obtain ⟨hy,hy'⟩ := mem_cell.mp (o.fix_cell (mul_mem_mul ha hb) h₁
    (mem_cell.mpr ⟨hz,rfl⟩))
  refine ⟨a,b,x,_,o,ha,hb,hx,hy,hl,by rw [hy'];exact hr,
    by rw [hy'];exact hi.trans hj,?_,w,(mem_filter.mp hw).1,(mem_filter.mp hw).2,
    by rw [hy'];exact lt_of_le_of_lt (hw' _ hv) hj,fun _ h h' => hw' _ (mem_filter.mpr ⟨h,h'⟩)⟩
  have hx' := unit_ne (o.unM _ hx)
  have hz' := unit_ne (o.unM _ hz)
  field_simp

namespace Walk
variable (o : Walk P A M B α β a b x y)
include o

theorem unX : ‖x‖=1 := o.unM _ o.hx
theorem unY : ‖y‖=1 := o.unM _ o.hy
theorem unL : ‖a‖=1 := o.unA _ o.ha
theorem unR : ‖b‖=1 := o.unB _ o.hb

theorem step : ‖a/x‖=1 := by rw [norm_div,o.unL,o.unX,div_one]

theorem step_neg : φ (a/x)<0 := by
  rw [phase_div o.unL o.unX,o.low _ o.ha]
  exact sub_neg.mpr (o.mid _ o.hx).1

theorem top : y=b*(a/x) := by
  have hx := unit_ne o.unX
  rw [←mul_div_assoc,eq_div_iff hx,mul_comm y,mul_comm b,o.balance]

theorem sum : φ x+φ y=α+β := by
  rw [←phase_mul o.unX o.unY,o.balance,o.third (mul_mem_mul o.ha o.hb)]

theorem direct (hz : z∈M) (hne : z≠x) (hd : φ z<φ y) : z/(a/x)∈M := by
  rcases o.factor o.ha o.hb hz o.hx hne with ⟨w,hw,he⟩|hc|⟨w,hw,he⟩
  · rwa [div_div_eq_mul_div,he,mul_div_cancel_left₀ _ (unit_ne o.unL)]
  · have := o.third hc
    rw [phase_mul (o.unM _ hz) o.unX] at this
    linarith [o.sum]
  have hh := congrArg φ he
  rw [phase_mul (o.unM _ hz) o.unX,phase_mul o.unR (o.unM _ hw),o.high _ o.hb] at hh
  linarith [o.sum,(o.mid _ hw).1]

theorem reverse (hz : z∈M) (hne : z≠y) (hd : φ x<φ z) : z*(a/x)∈M := by
  rcases o.factor o.ha o.hb hz o.hy hne with ⟨w,hw,he⟩|hc|⟨w,hw,he⟩
  · have hh := congrArg φ he
    rw [phase_mul (o.unM _ hz) o.unY,phase_mul o.unL (o.unM _ hw),o.low _ o.ha] at hh
    linarith [o.sum,(o.mid _ hw).2]
  · have := o.third hc
    rw [phase_mul (o.unM _ hz) o.unY] at this
    linarith [o.sum]
  rw [o.top,mul_left_comm z b] at he
  rwa [mul_left_cancel₀ (unit_ne o.unR) he]

theorem advance (hz : z∈M) (hd : φ z<φ y) : z/(a/x)∈M := by
  by_cases he : z=x
  · subst z
    obtain ⟨w,hw,hx,hy,hmin⟩ := o.inner
    have hv := o.reverse hw (fun h => hy.ne (congrArg φ h)) hx
    have hφ : φ (w*(a/x))=φ x := by
      apply le_antisymm _ (o.min _ hv)
      by_contra! hh
      have := hmin _ hv hh
      rw [phase_mul (o.unM _ hw) o.step] at this
      linarith [o.step_neg]
    have h₁ := o.central hv o.hy (by rw [hφ];exact o.gap)
      (by rw [hφ];exact o.min) o.max
    have h₂ := o.central o.hx o.hy o.gap o.min o.max
    have hs := o.fix h₂ h₁ hw
    have h₃ := unit_ne (o.unM _ hw)
    have h₄ := unit_ne o.unY
    have h₅ := unit_ne o.step
    rwa [show x*y/(w*(a/x)*y)*w=x/(a/x) by field_simp] at hs
  exact o.direct hz he hd

theorem scale : M.image φ = ruler (φ y) (-φ (a/x)) (classes M) := by
  apply ruler_of_step (neg_pos.mpr o.step_neg)
  intro z hz hn
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_,o.advance hw (lt_of_le_of_ne (o.max _ hw) hn),
    by rw [phase_div (o.unM _ hw) o.step,sub_eq_add_neg]⟩

end Walk

end Directions.BandGap.Lift.Drop.Gram.Three
