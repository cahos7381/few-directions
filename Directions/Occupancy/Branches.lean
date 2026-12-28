module

public import Directions.Occupancy.OrderedProducts

/-!
# The two branches of a hyperbola with its centre

Work with absolute values of the first coordinates, all distinct.
If the branches interlace, two adjacent changes of branch give extra
negative products strictly between consecutive squares. If they are
separated, the two positive product ranges are disjoint.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Branches

structure Side (D E : Finset ℝ) (S : Finset ℂ) (u : ℂ → ℝ) : Prop where
  pos : ∀ x ∈ S, 0 < u x
  inj : Set.InjOn u ↑S
  same : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → u x * u y ∈ D
  sq : ∀ x ∈ S, (u x)^2 ∈ E

structure Both (D E : Finset ℝ) (S T : Finset ℂ) (u v : ℂ → ℝ) : Prop where
  left : Side D E S u
  right : Side D E T v
  diff : ∀ x ∈ S, ∀ y ∈ T, u x ≠ v y
  mixed : ∀ x ∈ S, ∀ y ∈ T, u x * v y ∈ E

variable {D E : Finset ℝ} {S T : Finset ℂ} {u v : ℂ → ℝ} {x y z : ℂ}

theorem Side.lower (h : Side D E S u) : 2*S.card ≤ D.card+3 :=
  ordered_restricted h.inj (fun _ hx _ _ ht => mul_lt_mul_of_pos_left ht (h.pos _ hx))
    mul_comm h.same

def squares (S : Finset ℂ) (u : ℂ → ℝ) := S.image (fun x => (u x)^2)

theorem Side.card (h : Side D E S u) : (squares S u).card = S.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  exact h.inj hx hy ((sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (by
    have := h.pos x hx
    have := h.pos y hy
    linarith))

theorem Both.swap (h : Both D E S T u v) : Both D E T S v u :=
  ⟨h.right,h.left,fun _ hy _ hx => (h.diff _ hx _ hy).symm,
    fun _ hy _ hx => by rw [mul_comm]; exact h.mixed _ hx _ hy⟩

theorem Both.base (h : Both D E S T u v) :
    S.card+T.card ≤ E.card := by
  have hd : Disjoint (squares S u) (squares T v) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,he⟩ := mem_image.mp hz'
    exact h.diff _ ha _ hb ((sq_eq_sq_iff_eq_or_eq_neg.mp he.symm).resolve_right
      (by have := h.left.pos _ ha; have := h.right.pos _ hb; linarith))
  have hs : squares S u ⊆ E := image_subset_iff.mpr h.left.sq
  have ht : squares T v ⊆ E := image_subset_iff.mpr h.right.sq
  have := card_le_card (union_subset hs ht)
  rwa [card_union_of_disjoint hd,h.left.card,h.right.card] at this

theorem Both.separated (h : Both D E S T u v)
    (hs : ∀ x ∈ S, ∀ y ∈ T, u x < v y) :
    2*(S.card+T.card) ≤ D.card+6 := by
  let B := D.filter (fun r => ∃ x ∈ S, ∃ y ∈ S, u x * u y = r)
  have hl : Side B E S u := by
    refine ⟨h.left.pos,h.left.inj,?_,h.left.sq⟩
    intro x hx y hy hne
    exact mem_filter.mpr ⟨h.left.same _ hx _ hy hne,x,hx,y,hy,rfl⟩
  have hr : Side (D \ B) E T v := by
    refine ⟨h.right.pos,h.right.inj,?_,h.right.sq⟩
    intro x hx y hy hne
    refine mem_sdiff.mpr ⟨h.right.same _ hx _ hy hne,fun hh => ?_⟩
    obtain ⟨a,ha,b,hb,he⟩ := (mem_filter.mp hh).2
    exact (mul_lt_mul_of_pos_right (hs _ ha _ hx) (h.left.pos _ hb) |>.trans
      (mul_lt_mul_of_pos_left (hs _ hb _ hy) (h.right.pos _ hx))).ne he
  have := hl.lower
  have := hr.lower
  have := card_sdiff_add_card_eq_card (show B ⊆ D from filter_subset ..)
  omega

theorem Both.between (h : Both D E S T u v)
    (hx : x ∈ S) (hy : y ∈ T) (hlt : u x < v y) :
    ∃ w ∈ E, (u x)^2 < w ∧ w < (v y)^2 ∧ w ∉ squares S u ∧ w ∉ squares T v := by
  obtain ⟨a,ha,hmax⟩ := (S.filter (fun t => u t < v y)).exists_max_image u
    ⟨x,mem_filter.mpr ⟨hx,hlt⟩⟩
  obtain ⟨ha,hay⟩ := mem_filter.mp ha
  obtain ⟨b,hb,hmin⟩ := (T.filter (fun t => u a < v t)).exists_min_image v
    ⟨y,mem_filter.mpr ⟨hy,hay⟩⟩
  obtain ⟨hb,hab⟩ := mem_filter.mp hb
  have hxa := hmax x (mem_filter.mpr ⟨hx,hlt⟩)
  have hby := hmin y (mem_filter.mpr ⟨hy,hay⟩)
  have hp := h.left.pos _ ha
  have hp' := h.right.pos _ hb
  have h1 : u a ^2 < u a * v b := by rw [pow_two]; exact mul_lt_mul_of_pos_left hab hp
  have h2 : u a * v b < v b ^2 := by rw [pow_two]; exact mul_lt_mul_of_pos_right hab hp'
  refine ⟨_, h.mixed _ ha _ hb, lt_of_le_of_lt (pow_le_pow_left₀
    (h.left.pos _ hx).le hxa 2) h1, lt_of_lt_of_le h2 (pow_le_pow_left₀ hp'.le hby 2),?_,?_⟩
  · intro hh
    obtain ⟨w,hw,he⟩ := mem_image.mp hh
    have hw' := h.left.pos _ hw
    have hwb : u w < v b := by nlinarith
    have := hmax w (mem_filter.mpr ⟨hw,hwb.trans_le hby⟩)
    nlinarith
  · intro hh
    obtain ⟨w,hw,he⟩ := mem_image.mp hh
    have hw' := h.right.pos _ hw
    have haw : u a < v w := by nlinarith
    have := hmin w (mem_filter.mpr ⟨hw,haw⟩)
    nlinarith

theorem Both.changes (h : Both D E S T u v)
    {a b c d : ℂ} (ha : a ∈ S) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ S)
    (hab : u a < v b) (hbc : v b ≤ v c) (hcd : v c < u d) :
    S.card+T.card+2 ≤ E.card := by
  obtain ⟨w,hw,_,hwb,hws,hwt⟩ := h.between ha hb hab
  obtain ⟨z,hz,hcz,_,hzt,hzs⟩ := h.swap.between hc hd hcd
  have hwz := hwb.trans (lt_of_le_of_lt (pow_le_pow_left₀ (h.right.pos _ hb).le hbc 2) hcz)
  have hb : squares S u ∪ squares T v ⊆ E :=
    union_subset (image_subset_iff.mpr h.left.sq) (image_subset_iff.mpr h.right.sq)
  have hcard : (squares S u ∪ squares T v).card = S.card+T.card := by
    rw [card_union_of_disjoint,h.left.card,h.right.card]
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨y,hy,he⟩ := mem_image.mp ht'
    exact h.diff _ hx _ hy ((sq_eq_sq_iff_eq_or_eq_neg.mp he.symm).resolve_right
      (by have := h.left.pos _ hx; have := h.right.pos _ hy; linarith))
  have := card_le_card (insert_subset hw (insert_subset hz hb))
  rwa [card_insert_of_notMem (by simp [hwz.ne,hws,hwt]),
    card_insert_of_notMem (by simp [hzs,hzt]),hcard] at this

theorem Both.total (h : Both D E S T u v) (hn : 5 ≤ S.card+T.card) :
    2*(S.card+T.card) ≤ D.card+E.card+1 := by
  have hb := h.base
  by_cases h₁ : ∀ x ∈ S, ∀ y ∈ T, u x < v y
  · have := h.separated h₁; omega
  by_cases h₂ : ∀ x ∈ T, ∀ y ∈ S, v x < u y
  · have := h.swap.separated h₂; omega
  push Not at h₁ h₂
  obtain ⟨d,hd,c,hc,hcd⟩ := h₁
  obtain ⟨b,hb',a,ha,hab⟩ := h₂
  have hcd' := hcd.lt_of_ne (h.diff _ hd _ hc).symm
  have hab' := hab.lt_of_ne (h.diff _ ha _ hb')
  have he : S.card+T.card+2 ≤ E.card := by
    by_cases hbc : v b ≤ v c
    · exact h.changes ha hb' hc hd hab' hbc hcd'
    rcases lt_or_gt_of_ne (h.diff _ ha _ hc) with h' | h'
    · exact h.changes ha hc hc hd h' le_rfl hcd'
    rw [add_comm S.card]
    exact h.swap.changes hc ha ha hb' h' le_rfl hab'
  have := h.left.lower
  have := h.right.lower
  omega

end Branches

end Directions
