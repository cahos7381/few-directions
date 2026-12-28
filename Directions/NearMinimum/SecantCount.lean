module

public import Directions.NearMinimum.SecantTypes

/-!
# Counting all secant pairs of a two-tangent pole

A non-diametral secant can be ordered uniquely as w, u*w, where
u is the second contact after normalization. Its first endpoint
solves w² − w + 1 = 0, and there are two secants or none.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Twin.Short

open Chord Apex Solo

variable {h r : ℕ} {x y : ℂ}

theorem orient_side (a : Short h r) (hx : x ∈ lateral h (pole h r)) :
    h = 4*r ∧ ∃ w ∈ roots h, w^2-w+1 = 0 ∧ (x = w ∨ x = edge h^r*w) := by
  let p := pole h r
  let y := partner p x
  obtain ⟨hh,hne⟩ := mem_filter.mp hx
  obtain ⟨hx,_,hy⟩ := mem_heads.mp hh
  have hc : Through p x y := through_partner (roots_unit a.pos hx) a.external.off
  have he := (a.first.dichotomy a.last a.different hc (a.external.different hh) a.pos
    (one_mem_roots a.pos) (edge_pow a.pos r) hx hy).resolve_left (fun e => hne (show y = -x by rw [e,neg_neg]))
  rw [one_pow] at he
  have hq : (edge h^r)^2 = -1 := by linear_combination he.1
  refine ⟨(quarter_order a).mp hq,?_⟩
  have hy' : y^2 = (edge h^r*x)^2 := by rw [mul_pow,hq];linear_combination he.2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy' with e|e
  · exact ⟨x,hx,(quarter_secant hq a.first a.last a.different).mp (by rwa [←e]),Or.inl rfl⟩
  have heq : edge h^r*y = x := by rw [e,mul_neg,←mul_assoc,←sq,hq,neg_one_mul,neg_neg]
  exact ⟨y,hy,(quarter_secant hq a.first a.last a.different).mp
    (by rw [heq];exact hc.swap),Or.inr heq.symm⟩

theorem lateral_unique (a : Short h r) (hq : h = 4*r) {w : ℂ} (hw : w ∈ roots h)
    (he : w^2-w+1 = 0) (hx : x ∈ lateral h (pole h r)) (hy : y ∈ lateral h (pole h r))
    (h₁ : x = w ∨ x = edge h^r*w) (h₂ : y = w ∨ y = edge h^r*w) : x = y := by
  have hc := (quarter_secant ((quarter_order a).mpr hq) a.first a.last a.different).mpr he
  have hh := hc.side a.radius (roots_unit a.pos hw)
  have hu := (mem_heads.mp (mem_filter.mp hx).1).2.1
  have hv := (mem_heads.mp (mem_filter.mp hy).1).2.1
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
  · rfl
  · exact ((hh.mp hu).not_ge hv.le).elim
  · exact ((hh.mp hv).not_ge hu.le).elim
  rfl

theorem lateral_bound (a : Short h r) : (lateral h (pole h r)).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp h
  obtain ⟨hq,w,hw,he,hx'⟩ := a.orient_side hx
  obtain ⟨_,v,hv,hf,hy'⟩ := a.orient_side hy
  obtain ⟨_,u,hu,hg,hz'⟩ := a.orient_side hz
  have wv : w ≠ v := fun e => hxy (a.lateral_unique hq hw he hx hy hx' (by rwa [e]))
  have wu : w ≠ u := fun e => hxz (a.lateral_unique hq hw he hx hz hx' (by rwa [e]))
  have vu : v ≠ u := fun e => hyz (a.lateral_unique hq hv hf hy hz hy' (by rwa [e]))
  have h1 : w+v = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr wv)
    linear_combination he-hf
  have h2 : w+u = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr wu)
    linear_combination he-hg
  exact vu (add_left_cancel (h1.trans h2.symm))

theorem lateral_exists (a : Short h r) (hq : h = 4*r) (hd : 3 ∣ h) :
    (lateral h (pole h r)).Nonempty := by
  have he : Even h := Nat.even_iff.mpr (by omega)
  obtain ⟨w,hw,hw'⟩ := sixth_root a.pos he hd
  have h1 := roots_unit a.pos hw
  have h0 := unit_ne h1
  let u := edge h^r
  have hw2 := mul_mem_roots a.pos (edge_pow a.pos r) hw
  have hc := (quarter_secant ((quarter_order a).mpr hq) a.first a.last a.different).mpr hw'
  have hn : w ≠ u*w := fun e => a.different (mul_right_cancel₀ h0 ((one_mul w).trans e))
  have ht : u*w ≠ -w := fun e =>
    a.first.not_opposite a.last a.different (mul_right_cancel₀ h0 (by rw [one_mul,neg_mul,e,neg_neg]))
  rcases a.external.orient hw hw2 hn hc with hh|hh
  · exact ⟨_,mem_filter.mpr ⟨hh,by rw [hc.partner_eq h1 a.external.off];exact ht⟩⟩
  exact ⟨_,mem_filter.mpr ⟨hh,by rw [hc.swap.partner_eq (roots_unit a.pos hw2) a.external.off];exact fun h => ht (neg_eq_iff_eq_neg.mp h.symm)⟩⟩

theorem lateral_card (a : Short h r) :
    (lateral h (pole h r)).card = if h = 4*r ∧ 3 ∣ h then 2 else 0 := by
  split
  next he =>
    obtain ⟨x,hx⟩ := a.lateral_exists he.1 he.2
    obtain ⟨hy,hn⟩ := a.external.lateral_pair a.axis_root hx
    have hl := one_lt_card.mpr ⟨_,hy,_,hx,hn⟩
    exact le_antisymm a.lateral_bound hl
  next he =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hq,w,hw,hw',_⟩ := a.orient_side hx
    exact he ⟨hq,third_dvd a.pos (Nat.even_iff.mpr (by omega)) hw hw'⟩

def defect (h r : ℕ) : ℕ :=
  (if Even h ∧ Even r then 1 else 0) + (if h = 4*r ∧ 3 ∣ h then 2 else 0)

theorem heads_card (a : Short h r) : (heads h (pole h r)).card = defect h r := by
  rw [parts,card_union_of_disjoint (separate ..),a.axial_card,a.lateral_card,defect]

theorem defect_bound (h r : ℕ) : defect h r ≤ 3 := by
  unfold defect;split_ifs <;> omega

end Twin.Short

end Directions
