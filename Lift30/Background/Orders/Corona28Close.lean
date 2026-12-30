module

public import Lift30.Background.Orders.Corona28Common

/-!
# Completing the product loses no more than completing the point set

All products of two fibres are full except possibly the square of one
small fibre. In particular the h-th powers of products coincide exactly
when their rational-angle classes coincide.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P A B : Finset ℂ} {h k : ℕ} {x y e : ℝ} {a b : ℂ}

theorem phase_pow_image (hu : UnitSet P) (h : ℕ) :
    (P.image (·^h)).image phase = (P.image phase).image (fun x : ℝ => h*x) := by
  rw [image_image,image_image]
  exact image_congr fun _ hx => phase_pow (hu _ hx) h

theorem classes_pow (hu : UnitSet P) (hh : 0<h) :
    classes (P.image (·^h)) = classes P := by
  have hi : Function.Injective (fun x : ℝ => h*x) :=
    fun _ _ he => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hh.ne') he
  rw [classes,phase_pow_image hu,card_image_of_injective _ hi]
  rfl

theorem classes_le_pow (hu : UnitSet P) (hh : 0<h) :
    classes P ≤ (P.image (·^h)).card := by
  rw [←classes_pow hu hh]
  exact card_image_le

theorem power_card_iff (hu : UnitSet P) (hh : 0<h) :
    (P.image (·^h)).card = classes P ↔
      ∀ a∈P, ∀ b∈P, phase a = phase b → a^h=b^h := by
  rw [←classes_pow hu hh,classes,eq_comm,card_image_iff]
  constructor
  · intro hi a ha b hb he
    apply hi (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    rw [phase_pow (hu _ ha),phase_pow (hu _ hb),he]
  intro he u hu' v hv' huv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu'
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv'
  rw [phase_pow (hu _ ha),phase_pow (hu _ hb)] at huv
  exact he _ ha _ hb (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hh.ne') huv)

theorem cell_gaps (hu : UnitSet P) (hh : 0<h) (e : ℝ) :
    fill (cell P e) h \ cell P e ⊆ fill P h \ P := by
  intro z hz
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  obtain ⟨a,ha,he⟩ := (in_fill hh).mp hz
  obtain ⟨ha,ha'⟩ := mem_cell.mp ha
  refine mem_sdiff.mpr ⟨(in_fill hh).mpr ⟨_,ha,he⟩,?_⟩
  intro hz'
  apply hn
  exact mem_cell.mpr ⟨hz',((phase_eq (hu _ hz') (hu _ ha)).mpr ⟨_,hh,he.symm⟩).trans ha'⟩

namespace Common

variable (o : Common P h)
include o

theorem power_card : (P.image (·^h)).card = classes P :=
  (power_card_iff o.unit o.pos).mpr fun _ ha _ hb => (o.eq_iff ha hb).mpr

theorem completion_card : (fill P h).card = classes P*h := by
  rw [fill_card o.unit o.pos,o.power_card]

theorem point_limit : P.card ≤ classes P*h := by
  rw [←o.completion_card]
  exact card_le_card (fill_sub o.pos P)

theorem cell_limit (he : e∈P.image phase) :
    h+P.card ≤ (cell P e).card+classes P*h := by
  have hc := card_le_card (cell_gaps o.unit o.pos e)
  have h₁ := card_sdiff_add_card_eq_card (fill_sub o.pos (cell P e))
  have h₂ := card_sdiff_add_card_eq_card (fill_sub o.pos P)
  rw [(o.orbit e he).filled_card (cell_unit o.unit _) o.pos (cell_nonempty.mpr he)] at h₁
  rw [o.completion_card] at h₂
  omega

theorem least :
    ∃ e∈P.image phase, ∀ x∈P.image phase, (cell P e).card≤(cell P x).card := by
  have hn : (P.image phase).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0<2) o.width)
  exact exists_min_image _ (fun x => (cell P x).card) hn

theorem small_cell (he : e∈P.image phase)
    (hmin : ∀ x∈P.image phase, (cell P e).card≤(cell P x).card)
    (hx : x∈P.image phase) (hy : y∈P.image phase)
    (hs : (cell P x).card+(cell P y).card≤h) :
    x=e ∧ y=e := by
  have hxy : x=y := by
    by_contra hn
    exact (o.dense x hx y hy hn).not_ge hs
  subst y
  suffices x=e by exact ⟨this,this⟩
  by_contra hn
  have := o.dense x hx e he hn
  have := hmin x hx
  omega

theorem product_gaps (he : e∈P.image phase)
    (hmin : ∀ x∈P.image phase, (cell P e).card≤(cell P x).card) :
    fill (P*P) h \ (P*P) ⊆ fill (cell P e * cell P e) h \ (cell P e * cell P e) := by
  intro z hz
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  obtain ⟨w,hw,hw'⟩ := (in_fill o.pos).mp hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hw
  have hx := mem_image_of_mem phase ha
  have hy := mem_image_of_mem phase hb
  have ha' : a∈cell P (phase a) := mem_cell.mpr ⟨ha,rfl⟩
  have hb' : b∈cell P (phase b) := mem_cell.mpr ⟨hb,rfl⟩
  have hs : (cell P (phase a)).card+(cell P (phase b)).card≤h := by
    by_contra! hs
    apply hn
    apply mul_subset_mul (cell_subset (P:=P) (x:=phase a)) (cell_subset (P:=P) (x:=phase b))
    rw [(o.orbit _ hx).full (o.orbit _ hy) (cell_unit o.unit _) (cell_unit o.unit _) o.pos ha' hb' hs]
    exact (mem_lift o.pos).mpr (mem_singleton.mpr hw'.symm)
  obtain ⟨ha'',hb''⟩ := o.small_cell he hmin hx hy hs
  exact mem_sdiff.mpr ⟨(in_fill o.pos).mpr ⟨_,mul_mem_mul (mem_cell.mpr ⟨ha,ha''⟩)
    (mem_cell.mpr ⟨hb,hb''⟩),hw'⟩,fun hz' => hn (mul_subset_mul cell_subset cell_subset hz')⟩

theorem product_limit (he : e∈P.image phase)
    (hmin : ∀ x∈P.image phase, (cell P e).card≤(cell P x).card) :
    (fill (P*P) h).card + (cell P e * cell P e).card ≤ (P*P).card + h := by
  have hc := card_le_card (o.product_gaps he hmin)
  have h₁ := card_sdiff_add_card_eq_card (fill_sub o.pos (cell P e * cell P e))
  have h₂ := card_sdiff_add_card_eq_card (fill_sub o.pos (P*P))
  have ho := o.orbit e he
  have hu := cell_unit o.unit e
  have hn := cell_nonempty.mpr he
  rw [(ho.mul ho).filled_card (unit_mul hu hu) o.pos (hn.mul hn)] at h₁
  omega

theorem completion_limit :
    (fill (P*P) h).card + P.card ≤ (P*P).card + classes P*h := by
  obtain ⟨e,he,hmin⟩ := o.least
  have h₁ := o.product_limit he hmin
  have h₂ := right_size (cell_unit o.unit _) (cell_nonempty.mpr he) (cell P e)
  have h₃ := o.cell_limit he
  omega

theorem product_power_card : ((P*P).image (·^h)).card = classes (P*P) := by
  have hu := unit_mul o.unit o.unit
  apply le_antisymm _ (classes_le_pow hu o.pos)
  rw [phase_count o.unit o.small]
  have hh := o.completion_limit
  rw [fill_card hu o.pos] at hh
  have hi := o.point_limit
  have hs := o.small
  have he : ((P*P).image (·^h)).card*h < (2*classes P)*h := by
    rw [mul_assoc]
    omega
  exact Nat.le_sub_one_of_lt (Nat.lt_of_mul_lt_mul_right he)

theorem product_iff (ha : a∈P*P) (hb : b∈P*P) : a^h=b^h ↔ phase a=phase b :=
  ⟨fun he => (phase_eq (unit_mul o.unit o.unit _ ha) (unit_mul o.unit o.unit _ hb)).mpr ⟨_,o.pos,he⟩,
   (power_card_iff (unit_mul o.unit o.unit) o.pos).mp o.product_power_card a ha b hb⟩

theorem product_completion_card : (fill (P*P) h).card = (2*classes P-1)*h := by
  rw [fill_card (unit_mul o.unit o.unit) o.pos,o.product_power_card,phase_count o.unit o.small]

end Common

end Directions.Corona
