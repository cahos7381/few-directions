/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatGeometry

/-!
# Projection bins and their true ordinal intervals
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver.Selection

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z U₀ V₀ : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves
variable {α β : Type*} {z : ℂ} {r₀ w₀ : ℝ} {p₀ : ℂ → ℝ}

namespace Geometry

variable (h : Geometry P F K) {a₁ b₁ a₂ b₂ : ℤ} {c₁ c₂ : ℤ × ℤ}

def xs (a : ℤ) := (lhs F).filter fun x => h.xi x=a
def ys (b : ℤ) := (rhs F).filter fun y => h.yi y=b
def leftKeys := (lhs F).image h.xi
def rightKeys := (rhs F).image h.yi
def grid := h.leftKeys ×ˢ h.rightKeys

def key (e : ℂ × ℂ) := (h.xi e.1,h.yi e.2)

def product (c : ℤ × ℤ) := h.xs c.1 ×ˢ h.ys c.2

def labels (c : ℤ × ℤ) := (Finset.range (slopeSet P).card).filter fun i =>
    (∃ e ∈ h.product c, time P e ≤ i) ∧ (∃ f ∈ h.product c, i ≤ time P f)

theorem xs_sub (a : ℤ) : h.xs a ⊆ P := (filter_subset _ _).trans h.narrow.inputs
theorem ys_sub (b : ℤ) : h.ys b ⊆ P := (filter_subset _ _).trans h.narrow.outputs

theorem keys {e : ℂ × ℂ} (he : e ∈ F) : h.key e ∈ h.grid := by
  obtain ⟨hx,hy⟩ := mem_product.mp (endpoints _ he)
  exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩

theorem owned {e : ℂ × ℂ} (he : e ∈ F) : e ∈ h.product (h.key e) := by
  obtain ⟨hx,hy⟩ := mem_product.mp (endpoints _ he)
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,mem_filter.mpr ⟨hy,rfl⟩⟩

theorem pin (hx : x ∈ lhs F) (hu : u ∈ lhs F) (hne : x ≠ u) (hy : y ∈ rhs F) (hv : v ∈ rhs F)
    (h₁ : tick P x y ≤ tick P x u) (h₂ : tick P x u ≤ tick P x v) : h.xi x = h.xi u := by
  have hs : 0 ≤ swing P h.cut (tick P x u) := abs_nonneg _
  have hh (w) (hw : w ∈ rhs F) (h₃ : swing P h.cut (tick P x u) ≤ swing P h.cut (tick P x w)) :
      15*|h.height x-h.height u| ≤ 4*h.height x := by
    have ha := mul_le_mul_of_nonneg_left (h.narrow.small hx hu) hs
    have hb := mul_le_mul_of_nonneg_left (h.narrow.wide hw) hs
    have hc := mul_le_mul_of_nonneg_right h₃ (h.ypos hw).le
    have hd := h.magnitude (h.narrow.inputs hx) (h.narrow.inputs hu) hne
    have he := (h.direction hx hw).2
    unfold radiusAt at hc he
    linarith only [ha,hb,hc,hd,he]
  have h₄ : 15*|h.height x-h.height u| ≤ 4*h.height x :=
    (h.between hx hy hx hv h₁ h₂).elim (fun h' => hh _ hv h'.2) (fun h' => hh _ hy h'.2)
  exact dyad_equal (h.xpos hx) (h.xpos hu) (h.colors.heights _ hx _ hu)
    (by linarith only [h₄,le_abs_self (h.height x-h.height u),h.xpos hx])
    (by linarith only [h₄,neg_le_abs (h.height x-h.height u),h.xpos hx])

def base (b : ℤ) := 3*unitOf b/4

theorem base_pos (b : ℤ) : 0 < base b := by have := unit_pos b;unfold base;positivity

theorem spacing (hx : x ∈ lhs F) (hy : y ∈ h.ys b₁) :
    base b₁ ≤ horizontal x y ∧ horizontal x y ≤ 4*base b₁ := by
  obtain ⟨hy₀,rfl⟩ := mem_filter.mp hy
  obtain ⟨h₁,h₂⟩ := h.narrow.band hx hy₀
  obtain ⟨h₃,h₄⟩ := dyad_bounds (h.ypos hy₀)
  unfold base yi
  change 3*h.radiusAt y ≤ _ at h₁
  change _ ≤ 5*h.radiusAt y at h₂
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h.ypos hy₀]

theorem separates (a b : ℤ) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ x ∈ h.xs a, ∀ y ∈ h.ys b,
      1 ≤ (y.re-x.re)/r ∧ (y.re-x.re)/r ≤ 4 := by
  have hh := base_pos b
  rcases h.narrow.signed with hp|hn
  · refine ⟨base b,hh.ne',fun x hx y hy => ?_⟩
    have hu := h.spacing (mem_filter.mp hx).1 hy
    rw [horizontal,abs_of_pos (sub_pos.mpr (hp _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1))] at hu
    rw [le_div_iff₀ hh,div_le_iff₀ hh,one_mul]
    exact hu
  refine ⟨-base b,neg_ne_zero.mpr hh.ne',fun x hx y hy => ?_⟩
  have hu := h.spacing (mem_filter.mp hx).1 hy
  rw [horizontal,abs_of_neg (sub_neg.mpr (hn _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1))] at hu
  rw [←neg_div_neg_eq,neg_neg,le_div_iff₀ hh,div_le_iff₀ hh,one_mul]
  exact hu

theorem in_product {e : ℂ × ℂ} (he : e ∈ h.product c₁) :
    e.1 ∈ lhs F ∧ e.2 ∈ rhs F ∧ h.xi e.1=c₁.1 ∧ h.yi e.2=c₁.2 := by
  obtain ⟨hx,hy⟩ := mem_product.mp he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact ⟨hx,hy,hx',hy'⟩

theorem owns_time {e : ℂ × ℂ} (he : e ∈ h.product c₁) : time P e ∈ h.labels c₁ := by
  obtain ⟨hx,hy,_⟩ := h.in_product he
  exact mem_filter.mpr ⟨mem_range.mpr (h.narrow.edge hx hy).bound,
    ⟨e,he,le_rfl⟩,e,he,le_rfl⟩

theorem units {e : ℂ × ℂ} (he : e ∈ h.product c₁) :
    unitOf c₁.1 ≤ 6*swing P h.cut (time P e)*unitOf c₁.2 ∧
    swing P h.cut (time P e)*unitOf c₁.2 ≤ 4*unitOf c₁.1 := by
  obtain ⟨hx,hy,hx',hy'⟩ := h.in_product he
  rw [←hx',←hy']
  obtain ⟨h₁,h₂⟩ := h.direction hx hy
  have hs : 0 ≤ swing P h.cut (tick P e.1 e.2) := abs_nonneg _
  have h₃ : unitOf (h.xi e.1) ≤ h.height e.1 ∧ h.height e.1 < 2*unitOf (h.xi e.1) :=
    dyad_bounds (h.xpos hx)
  have h₄ := mul_le_mul_of_nonneg_left (dyad_bounds (h.ypos hy)).1 hs
  have h₅ := mul_le_mul_of_nonneg_left (dyad_bounds (h.ypos hy)).2.le hs
  unfold time xi yi at *
  constructor <;> linarith only [h₁,h₂,h₃.1,h₃.2,h₄,h₅]

theorem label_units (hj : j ∈ h.labels c₁) :
    unitOf c₁.1 ≤ 6*swing P h.cut j*unitOf c₁.2 ∧
    swing P h.cut j*unitOf c₁.2 ≤ 4*unitOf c₁.1 := by
  obtain ⟨_,⟨e,he,h₁⟩,f,hf,h₂⟩ := mem_filter.mp hj
  obtain ⟨hx,hy,_⟩ := h.in_product he
  obtain ⟨hu,hv,_⟩ := h.in_product hf
  have ha := (unit_pos c₁.2).le
  rcases h.between hx hy hu hv h₁ h₂ with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact ⟨(h.units he).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (by norm_num)) ha),
      (mul_le_mul_of_nonneg_right hr ha).trans (h.units hf).2⟩
  exact ⟨(h.units hf).1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by norm_num)) ha),
    (mul_le_mul_of_nonneg_right hr ha).trans (h.units he).2⟩

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
