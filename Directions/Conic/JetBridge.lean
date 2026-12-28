module

public import Directions.Conic.JetOverlap

/-!
# A missing direction between opposite sides of a fan
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem bridge (hx : x∈P) (hy : y∈P) (hp : p∈P) (hg : General P)
    (hl : x.re<p.re) (hr : p.re<y.re) :
    |slope p x-slope x y| < |slope p x-slope p y| ∧
    |slope x y-slope p y| < |slope p x-slope p y| := by
  have hne : slope p x≠slope p y := by
    intro he
    have hz := hg.fan_injective hp (erase_subset p P) (notMem_erase _ _)
      (mem_erase.mpr ⟨ne_of_apply_ne _ hl.ne,hx⟩)
      (mem_erase.mpr ⟨ne_of_apply_ne _ hr.ne',hy⟩)
    apply (hl.trans hr).ne
    exact congrArg Complex.re (hz (by
      unfold fan
      rw [←code_on hl.ne',←code_on hr.ne,he]))
  have h : (p.re-x.re)*slope p x+(y.re-p.re)*slope p y =
      (y.re-x.re)*slope x y := by
    linarith [gap_eq hl.ne',gap_eq hr.ne,gap_eq (hl.trans hr).ne]
  have lt : (slope p x<slope x y ∧ slope x y<slope p y) ∨
            (slope p y<slope x y ∧ slope x y<slope p x) := by
    rcases hne.lt_or_gt with hh|hh
    · left
      have := mul_pos (sub_pos.mpr hr) (sub_pos.mpr hh)
      have := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hh)
      constructor <;> apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hl.trans hr).le) <;> linarith
    right
    have := mul_pos (sub_pos.mpr hr) (sub_pos.mpr hh)
    have := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hh)
    constructor <;> apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hl.trans hr).le) <;> linarith
  rcases lt with h|h
  · rw [abs_of_neg (sub_neg.mpr h.1),abs_of_neg (sub_neg.mpr (h.1.trans h.2)),
      abs_of_neg (sub_neg.mpr h.2)]
    constructor <;> linarith
  rw [abs_of_pos (sub_pos.mpr h.2),abs_of_pos (sub_pos.mpr (h.1.trans h.2)),
    abs_of_pos (sub_pos.mpr h.1)]
  constructor <;> linarith

def absent (P : Finset ℂ) (p : ℂ) := codes P \ (P.erase p).image (fan p)

theorem middle (hg : General P) (hp : p∈P)
    (hu : ∀ z∈P,z.re=p.re → z=p)
    (hl : ∃ x∈P,x.re<p.re) (hr : ∃ y∈P,p.re<y.re) :
    ∃ x∈P,∃ y∈P,x.re<y.re ∧ code (y-x)∈absent P p := by
  let A := P.filter (fun x => x.re<p.re)
  let B := P.filter (fun y => p.re<y.re)
  have hh : (A ×ˢ B).Nonempty := by
    obtain ⟨x,hx,he⟩ := hl
    obtain ⟨y,hy,he'⟩ := hr
    exact ⟨(x,y),mem_product.mpr ⟨mem_filter.mpr ⟨hx,he⟩,mem_filter.mpr ⟨hy,he'⟩⟩⟩
  obtain ⟨⟨x,y⟩,h,hmin⟩ := (A ×ˢ B).exists_min_image (fun e => |slope p e.1-slope p e.2|) hh
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨hx,he⟩ := mem_filter.mp ha
  obtain ⟨hy,he'⟩ := mem_filter.mp hb
  have hd := he.trans he'
  refine ⟨x,hx,y,hy,hd,mem_sdiff.mpr ⟨code_sub_mem hy hx (ne_of_apply_ne _ hd.ne'),?_⟩⟩
  intro h
  obtain ⟨z,hz,hz'⟩ := mem_image.mp h
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  have heq : slope p z=slope x y := congrArg chart hz'
  have hh := bridge hx hy hp hg he he'
  rw [←heq] at hh
  rcases lt_or_gt_of_ne (fun h => hne (hu _ hz h) : z.re≠p.re) with ht|ht
  · exact hh.2.not_ge (hmin (z,y) (mem_product.mpr ⟨mem_filter.mpr ⟨hz,ht⟩,hb⟩))
  exact hh.1.not_ge (hmin (x,z) (mem_product.mpr ⟨ha,mem_filter.mpr ⟨hz,ht⟩⟩))

theorem absent_card (hg : General P) (hp : p∈P) : (absent P p).card=slack P := by
  have hs : (P.erase p).image (fan p) ⊆ codes P := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact code_sub_mem (mem_erase.mp hx).2 hp (mem_erase.mp hx).1
  rw [absent,card_sdiff_of_subset hs,
    card_image_of_injOn (hg.fan_injective hp (erase_subset ..) (notMem_erase _ _)),
    card_erase_of_mem hp,slack,card_lines]

end Jet

end Directions
