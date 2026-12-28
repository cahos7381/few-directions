module

public import Directions.NearMinimum.ThreeDense

/-!
# Choosing and normalizing a longest chord
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Chord

variable {A : Finset ℂ} {x y t u : ℂ} {k : ℕ}

structure Widest (A : Finset ℂ) (t u : ℂ) : Prop where
  unit : Phase.UnitSet A
  ht : t ∈ A
  hu : u ∈ A
  height : u.im = t.im
  left : u.re = -t.re
  pos : 0 < t.re
  between : ∀ x ∈ A, x ≠ t → x ≠ u → -t.re < x.re ∧ x.re < t.re

theorem square_components (hx : ‖x‖ = 1) : x.re^2 + x.im^2 = 1 := by
  rw [pow_two,pow_two,←normSq_apply,normSq_eq_norm_sq,hx,one_pow]

theorem horizontal {z : ℂ} (hz : ‖z‖ = 1) (ha : ‖t‖ = 1) (hb : ‖u‖ = 1)
    (he : z*(t-u) = ↑‖t-u‖) (hn : t ≠ u) :
    (z*u).im = (z*t).im ∧ (z*u).re = -(z*t).re ∧ 0 < (z*t).re := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  rw [mul_sub] at he
  have hi := congrArg Complex.im he
  have hr := congrArg Complex.re he
  rw [sub_im,ofReal_im] at hi
  rw [sub_re,ofReal_re] at hr
  have h := sub_eq_zero.mp hi
  have h1 := square_components (x := z*t) (by rw [norm_mul,hz,ha,one_mul])
  have h2 := square_components (x := z*u) (by rw [norm_mul,hz,hb,one_mul])
  rw [h] at h1
  have heq : (z*u).re^2 = (z*t).re^2 := by linarith
  have hk := (sq_eq_sq_iff_eq_or_eq_neg.mp heq).resolve_left (by linarith)
  exact ⟨h.symm,hk,by linarith⟩

theorem widest (ha : 3 ≤ A.card) (hA : Phase.UnitSet A) :
    ∃ B t u, Widest B t u ∧ B.card = A.card ∧ (lines B).card = (lines A).card := by
  obtain ⟨a,ha',b,hb',hn⟩ := one_lt_card.mp (show 1 < A.card by omega)
  let f : ℂ × ℂ → ℝ := fun p => (p.1*conj p.2).re
  obtain ⟨⟨t,u⟩,hpair,hmin⟩ := exists_min_image (A ×ˢ A) f
    ⟨(a,b),mem_product.mpr ⟨ha',hb'⟩⟩
  obtain ⟨ht,hu⟩ := mem_product.mp hpair
  have hd (x) (hx : x ∈ A) (y) (hy : y ∈ A) : (t*conj u).re ≤ (x*conj y).re :=
    hmin (x,y) (mem_product.mpr ⟨hx,hy⟩)
  have ht' := hA t ht
  have hu' := hA u hu
  have hl := (hd _ ha' _ hb').trans_lt (dot_lt (hA _ ha') (hA _ hb') hn)
  have hne : t ≠ u := by rintro rfl;rw [unit_conj ht',one_re] at hl;exact lt_irrefl _ hl
  let z := conj (t-u)/(‖t-u‖ : ℂ)
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hz : ‖z‖ = 1 := by
    rw [show z = _ from rfl,norm_div,norm_conj,norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']
  have he : z*(t-u) = ↑‖t-u‖ := by
    unfold z
    rw [div_mul_eq_mul_div,mul_comm _ (t-u),Complex.mul_conj',pow_two,
      mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hp.ne')]
  let F := multiplyBy z (unit_ne hz)
  have hv : Phase.UnitSet (A.image F) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    change ‖z*y‖ = _
    rw [norm_mul,hz,hA _ hy,one_mul]
  obtain ⟨hi,hle,hpos⟩ := horizontal hz ht' hu' he hne
  refine ⟨A.image F,F t,F u,⟨hv,mem_image_of_mem F ht,mem_image_of_mem F hu,
    hi,hle,hpos,?_⟩,card_image_of_injective _ F.injective,card_lines_affine F A⟩
  intro y hy hyt hyu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hproj (v) : (z*v).re * ‖t-u‖ = (v*conj t).re - (v*conj u).re := by
    have hh : z*v*conj (z*(t-u)) = v*conj t - v*conj u := by
      rw [map_mul,show z*v*(conj z*conj (t-u)) = (z*conj z)*(v*conj (t-u)) by ring,
        unit_conj hz,one_mul,map_sub,mul_sub]
    rw [he,conj_ofReal] at hh
    simpa only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,sub_re] using congrArg Complex.re hh
  have hpt := hproj t
  rw [unit_conj ht',one_re] at hpt
  have he1 := dot_lt (hA _ hx) ht' (fun h => hyt (congrArg F h))
  have he2 := dot_lt (hA _ hx) hu' (fun h => hyu (congrArg F h))
  change -(z*t).re < (z*x).re ∧ (z*x).re < (z*t).re
  constructor
  · apply lt_of_mul_lt_mul_right _ hp.le
    rw [neg_mul,hpt,hproj]
    linarith [hd _ hx _ ht]
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [hproj,hpt]
  linarith [hd _ hx _ hu]


namespace Widest

theorem ne (a : Widest A t u) : t ≠ u := by
  intro he
  have h := a.left
  rw [←he] at h
  linarith [a.pos]

theorem turn_over (a : Widest A t u) :
    Widest (A.image (multiplyBy (-1) (by norm_num))) (-u) (-t) := by
  let F := multiplyBy (-1) (by norm_num)
  have hf (x : ℂ) : F x = -x := by simp [F]
  refine ⟨?_,hf u ▸ mem_image_of_mem F a.hu,hf t ▸ mem_image_of_mem F a.ht,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [multiplyBy_apply,neg_one_mul,norm_neg]
    exact a.unit _ hy
  · rw [neg_im,neg_im,a.height]
  · rw [neg_re,neg_re,a.left,neg_neg]
  · rw [neg_re,a.left,neg_neg]
    exact a.pos
  intro x hx h₁ h₂
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [multiplyBy_apply,neg_one_mul,neg_re,neg_re,a.left]
  have h := a.between y hy (fun e => h₂ ((hf y).trans (by rw [e])))
    (fun e => h₁ ((hf y).trans (by rw [e])))
  constructor <;> linarith

theorem vertical (a : Widest A t u) (hx : x ∈ A) (hxt : x ≠ t) (hxu : x ≠ u) :
    t.im^2 < x.im^2 := by
  have h := a.between x hx hxt hxu
  have ht := square_components (a.unit _ a.ht)
  have hy := square_components (a.unit _ hx)
  nlinarith [mul_pos (sub_pos.mpr h.2) (by linarith : 0 < x.re+t.re)]

end Widest

def up (A : Finset ℂ) (t u : ℂ) := ((A.erase t).erase u).filter (fun x => 0 < x.im)

theorem mem_up : x ∈ up A t u ↔ x ∈ A ∧ x ≠ t ∧ x ≠ u ∧ 0 < x.im := by
  simp only [up,mem_filter,mem_erase]
  tauto

theorem oriented (ha : 3 ≤ A.card) (hA : Phase.UnitSet A) (hk : 2*k+1 ≤ A.card) :
    ∃ B t u, Widest B t u ∧ B.card = A.card ∧ (lines B).card = (lines A).card ∧
      k ≤ (up B t u).card := by
  obtain ⟨B,t,u,a,hc,hl⟩ := widest ha hA
  by_cases h : k ≤ (up B t u).card
  · exact ⟨_,_,_,a,hc,hl,h⟩
  let F := multiplyBy (-1) (by norm_num)
  have hf (x : ℂ) : F x = -x := by simp [F]
  let W := up (B.image F) (-u) (-t)
  have hsub : (B.erase t).erase u ⊆ up B t u ∪ W.image (-·) := by
    intro x hx
    obtain ⟨hxu,hx⟩ := mem_erase.mp hx
    obtain ⟨hxt,hx⟩ := mem_erase.mp hx
    rcases lt_or_ge 0 x.im with hp|hp
    · exact mem_union_left _ (mem_up.mpr ⟨hx,hxt,hxu,hp⟩)
    have he := a.vertical hx hxt hxu
    have hi : x.im < 0 := hp.lt_of_ne (by intro e;rw [e] at he;nlinarith)
    exact mem_union_right _ (mem_image.mpr ⟨-x,mem_up.mpr ⟨mem_image.mpr ⟨x,hx,hf x⟩,
      neg_injective.ne hxu,neg_injective.ne hxt,by rwa [neg_im,neg_pos]⟩,neg_neg _⟩)
  have hs := (card_le_card hsub).trans (card_union_le ..)
  rw [card_erase_of_mem (mem_erase.mpr ⟨a.ne.symm,a.hu⟩),card_erase_of_mem a.ht,
    card_image_of_injective _ neg_injective] at hs
  exact ⟨B.image F,_,_,a.turn_over,(card_image_of_injective B F.injective).trans hc,
    (card_lines_affine F B).trans hl,by change k ≤ W.card;omega⟩

end Moving

end Directions
