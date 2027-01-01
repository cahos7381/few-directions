/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderMorph

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! Two prescribed point images determine a symmetry with specified sign.
This is the planar special case of Miyata, On symmetry groups of oriented
matroids, Corollary 4.3. We count points in open angular intervals. -/

structure Signed (P Q : Finset ℂ) (f : ℂ → ℂ) (k : ℤ) : Prop where
  injects : Set.InjOn f ↑P
  image : P.image f = Q
  unit : k*k=1
  triple : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
    signReal (turn x y z) = k * signReal (turn (f x) (f y) (f z))

variable {P Q R : Finset ℂ} {x y z w a b p q : ℂ} {f g : ℂ → ℂ} {k l : ℤ}

theorem units (hk : k*k=1) : k=1 ∨ k= -1 := by
  have ht : (k-1)*(k+1)=0 := by linear_combination hk
  rcases mul_eq_zero.mp ht with h|h <;> omega

namespace Signed

theorem oriented (h : Signed P Q f k) : Oriented P Q f :=
  ⟨h.injects,h.image,k,h.unit,h.triple⟩

theorem maps (h : Signed P Q f k) (hx : x ∈ P) : f x ∈ Q := h.oriented.maps hx

theorem reverse (h : Signed P Q f k) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) :
    signReal (turn (f x) (f y) (f z)) = k * signReal (turn x y z) := by
  rw [h.triple _ hx _ hy _ hz,←mul_assoc,h.unit,one_mul]

theorem comp (h : Signed P Q f k) (j : Signed Q R g l) : Signed P R (g ∘ f) (k*l) := by
  refine ⟨j.injects.comp h.injects (fun _ hx => h.maps hx),?_,?_,?_⟩
  · rw [←Finset.image_image,h.image,j.image]
  · rw [mul_mul_mul_comm,h.unit,j.unit,one_mul]
  intro x hx y hy z hz
  rw [h.triple _ hx _ hy _ hz,j.triple _ (h.maps hx) _ (h.maps hy) _ (h.maps hz),mul_assoc]
  rfl

end Signed

def sector (p q a z : ℂ) : Prop :=
  signReal (turn p q z) = signReal (turn p q a) ∧ 0 < turn p a z

def bound (P : Finset ℂ) (p q a : ℂ) := (P.filter (sector p q a)).card

private theorem plucker (p q a b z : ℂ) :
    turn p a z * turn p q b = turn p a b * turn p q z + turn p b z * turn p q a := by
  simp only [turn,det,Complex.sub_re,Complex.sub_im]
  ring

private theorem nested (ha : turn p q a ≠ 0) (hb : sector p q a b)
    (hz : sector p q b z) : sector p q a z := by
  refine ⟨hz.1.trans hb.1,?_⟩
  have ht := plucker p q a b z
  rcases lt_or_gt_of_ne ha with h|h
  · have bneg := signReal_neg.mp (hb.1.trans (signReal_neg.mpr h))
    have zneg := signReal_neg.mp (hz.1.trans (signReal_neg.mpr bneg))
    have hw := add_neg (mul_neg_of_pos_of_neg hb.2 zneg) (mul_neg_of_pos_of_neg hz.2 h)
    rw [←ht] at hw
    exact pos_of_mul_neg_left hw bneg.le
  have bpos := signReal_pos.mp (hb.1.trans (signReal_pos.mpr h))
  have zpos := signReal_pos.mp (hz.1.trans (signReal_pos.mpr bpos))
  have hw := add_pos (mul_pos hb.2 zpos) (mul_pos hz.2 h)
  rw [←ht] at hw
  exact pos_of_mul_pos_left hw bpos.le

private theorem decrease (ha : turn p q a ≠ 0) (hb : sector p q a b) (hm : b ∈ P) :
    bound P p q b < bound P p q a := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,nested ha hb h⟩
  intro hh
  have ht := (mem_filter.mp (hh (mem_filter.mpr ⟨hm,hb⟩))).2.2
  simp [turn] at ht

private theorem pull (h : Signed P Q f k) (hp : p ∈ P) (hq : q ∈ P) (ha : a ∈ P) :
    (P.filter fun z => k * signReal (turn p q z) = k * signReal (turn p q a) ∧
      k * signReal (turn p a z) = 1).card = bound Q (f p) (f q) (f a) := by
  refine h.oriented.filtered _ _ ?_
  intro z hz
  rw [sector,h.reverse hp hq hz,h.reverse hp hq ha,←signReal_pos,h.reverse hp ha hz]

private theorem same_ray (h : Signed P Q f k) (j : Signed P Q g k)
    (hp : p ∈ P) (hq : q ∈ P) (ha : a ∈ P)
    (ep : f p=g p) (eq : f q=g q) (hne : turn p q a ≠ 0) :
    turn (f p) (f a) (g a) = 0 := by
  have hc := (pull h hp hq ha).symm.trans (pull j hp hq ha)
  rw [←ep,←eq] at hc
  have hs := (h.reverse hp hq ha).trans (j.reverse hp hq ha).symm
  rw [←ep,←eq] at hs
  rcases lt_trichotomy (turn (f p) (f a) (g a)) 0 with ht|ht|ht
  · have ha' := (j.oriented.zero hp hq ha).not.mp hne
    rw [←ep,←eq] at ha'
    have hneg : 0 < turn (f p) (g a) (f a) := by
      rw [turn,det_swap]
      exact neg_pos.mpr ht
    exact absurd hc (ne_of_lt (decrease ha' ⟨hs,hneg⟩ (h.maps ha)))
  · exact ht
  exact absurd hc (ne_of_gt (decrease ((h.oriented.zero hp hq ha).not.mp hne)
    ⟨hs.symm,ht⟩ (j.maps ha)))

/-- Two lines through a point in general position with two anchors. -/
theorem intersection (h : turn p q a ≠ 0) (h₁ : turn p a b=0) (h₂ : turn q a b=0) :
    a=b := by
  have hi : turn p q a • (a-b) = turn p a b • (q-a) - turn q a b • (p-a) := by
    apply Complex.ext <;>
      simp only [turn,det,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
        smul_eq_mul] <;> ring
  rw [h₁,h₂,zero_smul,zero_smul,sub_self] at hi
  exact sub_eq_zero.mp ((smul_eq_zero.mp hi).resolve_left h)

private theorem match_off (h : Signed P Q f k) (j : Signed P Q g k)
    (hp : p ∈ P) (hq : q ∈ P) (ha : a ∈ P)
    (ep : f p=g p) (eq : f q=g q) (hne : turn p q a ≠ 0) : f a=g a := by
  apply intersection ((h.oriented.zero hp hq ha).not.mp hne)
  · exact same_ray h j hp hq ha ep eq hne
  apply same_ray h j hq hp ha eq ep
  have hz : turn q p a = -turn p q a := by
    simp only [turn,det,Complex.sub_re,Complex.sub_im]
    ring
  rw [hz]
  exact neg_ne_zero.mpr hne

/-- A specified sign and the images of two distinct points suffice. -/
theorem Signed.unique (h : Signed P Q f k) (j : Signed P Q g k) (hc : Critical P)
    (hp : p ∈ P) (hq : q ∈ P) (hn : p ≠ q) (ep : f p=g p) (eq : f q=g q)
    {a : ℂ} (ha : a ∈ P) : f a=g a := by
  by_cases hm : turn p q a ≠ 0
  · exact match_off h j hp hq ha ep eq hm
  by_cases he : a=p
  · exact he.symm ▸ ep
  obtain ⟨r,hr,ht⟩ := off hc hn
  have er := match_off h j hp hq hr ep eq ht
  refine match_off h j hp hr ha ep er ?_
  intro hv
  apply he
  symm
  apply intersection (a:=p) (p:=q) (q:=r)
  · have hw : turn q r p = turn p q r := by
      simp only [turn,det,Complex.sub_re,Complex.sub_im]
      ring
    rwa [hw]
  · have hw : turn q p a = -turn p q a := by
      simp only [turn,det,Complex.sub_re,Complex.sub_im]
      ring
    rwa [hw,neg_eq_zero,←not_ne_iff]
  · have hw : turn r p a = -turn p r a := by
      simp only [turn,det,Complex.sub_re,Complex.sub_im]
      ring
    rwa [hw,neg_eq_zero]

end Symmetry

end Directions.Critical
