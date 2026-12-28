module

public import Directions.Occupancy.GridOpen

/-!
# Two samples from a dilated hyperbolic fan, including poles on the axes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Strips

open Grid
open scoped Pointwise

variable {P A : Finset ℂ} {p : ℂ} {i j a b : Pt} {U : Finset ℝ}

def scale (p : ℂ) (i : Pt) : Ratio ℝ :=
  ⟨i.1*p.re,-(i.1^2)/i.2,-(i.1*p.im)/i.2⟩

def Scaled (p : ℂ) (i a : Pt) := a.2 ≠ 0 ∧ (scale p i).realRel a

theorem Scaled.rel (h : Scaled p i a) (hv : i.2 ≠ 0) :
    a.2*(i.1-p.im*a.1)*i.1 = -i.2*a.1*(a.1-i.1*p.re) := by
  have he := h.2.eq
  simp only [scale] at he
  field_simp at he
  linear_combination -he

theorem Scaled.unique (hi : Scaled p i a) (hj : Scaled p j a)
    (hv : i.2 ≠ 0) (hw : j.2 ≠ 0) (he : i.1 = j.1) : i = j := by
  have h : a.1*(a.1-i.1*p.re) ≠ 0 := by
    have hu := hi.2.eq
    exact hu ▸ mul_ne_zero hi.1 hi.2.den
  have h₁ := hi.rel hv
  rw [he] at h₁ h
  refine Prod.ext he ?_
  apply mul_right_cancel₀ h
  linear_combination h₁ - hj.rel hw

theorem Scaled.pair (hp : ¬Hyp p) (hp0 : p ≠ 0) (hu : ∀ u ∈ U, u ≠ 0) :
    TwoPerPair (Scaled p) (U ×ˢ U) := by
  intro a b hab J hJ h
  have hn (i) (hi : i ∈ J) := hu i.2 (mem_product.mp (hJ hi)).2
  have hi : Set.InjOn Prod.fst ↑J := fun i hi j hj =>
    (h i hi).1.unique (h j hj).1 (hn i hi) (hn j hj)
  rw [←card_image_of_injOn hi]
  let C := b.2*a.1-a.2*b.1
  let B := a.2*b.1*(b.1+p.re*p.im*a.1) - b.2*a.1*(a.1+p.re*p.im*b.1)
  have he (t) (ht : t ∈ J.image Prod.fst) :
      (p.re*C)*t^2 + B*t + (p.im*a.1*b.1*C) = 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨h₁,h₂⟩ := h i hi
    apply mul_left_cancel₀ (hu i.1 (mem_product.mp (hJ hi)).1)
    rw [mul_zero]
    unfold B C
    linear_combination b.1*(b.1-i.1*p.re)*(h₁.rel (hn i hi)) -
      a.1*(a.1-i.1*p.re)*(h₂.rel (hn i hi))
  by_contra! hc
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hc
  obtain ⟨ha,hb,hd⟩ := quadratic_vanish hxy hxz hyz (he x hx) (he y hy) (he z hz)
  obtain ⟨i,hi,_⟩ := mem_image.mp hx
  obtain ⟨h₁,h₂⟩ := h i hi
  have hne : a.1 ≠ b.1 := by
    intro h
    apply hab
    have hh := h₁.2
    unfold Ratio.realRel at hh
    rw [h] at hh
    exact Prod.ext h (hh.unique h₂.2)
  have hC : C = 0 := by
    by_contra hn
    have hpi := (mul_eq_zero.mp hd).resolve_right hn
    exact hp0 (Complex.ext ((mul_eq_zero.mp ha).resolve_right hn)
      ((mul_eq_zero.mp ((mul_eq_zero.mp hpi).resolve_right h₂.2.nz)).resolve_right h₁.2.nz))
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero h₁.1 h₂.2.nz) (sub_ne_zero.mpr hne.symm))
    (sub_ne_zero.mpr (Ne.symm hp))
  unfold B at hb
  rw [sub_eq_zero.mp hC] at hb
  linear_combination hb

theorem hyperbola (hg : General P) (hs : A ⊆ P) (ha : ∀ x ∈ A, Hyp x)
    (hn : 55000 ≤ A.card) (hm : 1000*(codes P).card ≤ 2174*A.card)
    (hp : p ∈ P) (he : ¬Hyp p) (hp0 : p ≠ 0) : False := by
  let U := A.image re
  have hi : Set.InjOn re ↑A := fun _ hx _ hy => (ha _ hx).eq (ha _ hy)
  have hc : U.card = A.card := card_image_of_injOn hi
  have hu : ∀ u ∈ U, u ≠ 0 := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact (ha x hx).re_ne_zero
  refine unbounded hg hs hn hm hp (fun h => he (ha _ h)) (hyper_lower ha)
    hi im (fun _ hx _ hy => (ha _ hx).eq_of_im (ha _ hy)) (·*·) (fun t => chart (-t)) (U*U)
    (fun _ hx _ hy => (ha _ hx).slope (ha _ hy))
    ?_ (fun _ hd => SecondGrid.hyper_chord ha hd)
    (fun _ hx => mul_right_injective₀ (ha _ hx).re_ne_zero)
    ?_ (Scaled p) ?_ ?_ (Scaled.pair he hp0 hu)
  · intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact ⟨u,hu,v,hv,rfl⟩
  · intro hk
    obtain ⟨B,hb,hb',ht⟩ := product_axis hu (card_pos.mp (by omega)) hk
    exact ⟨_,hb,hb',_,ht,fun _ h _ h' => mul_mem_mul h h'⟩
  · intro t ht hne hf u hu' v hv
    refine ⟨mul_ne_zero (ha _ hv).re_ne_zero ?_,
      SecondGrid.dilate_at (ha _ ht) (ha _ hu') (ha _ hv) hne⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_mul.mp (SecondGrid.hyper_chord ha hf)
    exact hxy ▸ mul_ne_zero (hu _ hx) (hu _ hy)
  exact fun i _ h => hyper (f := scale p i) (fun _ hx => (h _ hx).2)

end Strips

end Directions
