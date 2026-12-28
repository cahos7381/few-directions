module

public import Directions.Occupancy.SecondGrid

/-!
# Excluding a noncentral exception to a large hyperbola
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise
open Grid

namespace SecondGrid

variable {P A : Finset ℂ} {p t u v : ℂ} {d : ℂ}

theorem hyper_chord (ha : ∀ x ∈ A, Hyp x) (hd : d ∈ codes A) :
    chart (-d) ∈ A.image re * A.image re := by
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
  rw [(ha _ hx).slope (ha _ hy) hne]
  exact mul_mem_mul (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

def dilate (p : ℂ) (i : ℂ × ℂ) : Ratio ℝ :=
  ⟨i.1.re*p.re, -(i.1.re^2)/i.2.re, -(i.1.re*p.im)/i.2.re⟩

theorem dilate_good (hp : ¬Hyp p) (hu : Hyp u) (hv : Hyp v) :
    (dilate p (u,v)).Good := by
  intro he
  apply hyper_good hu hp
  simp only [dilate, ← mul_div_assoc] at he
  exact (div_left_inj₀ hv.re_ne_zero).mp he

theorem dilate_inj (hp : p ≠ 0) (ha : ∀ x ∈ A, Hyp x) :
    Set.InjOn (dilate p) ↑(A ×ˢ A) := by
  rintro ⟨u,v⟩ h ⟨x,y⟩ h' he
  obtain ⟨hu,hv⟩ := mem_product.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h'
  have ha' := congrArg Ratio.a he
  have hb := congrArg Ratio.b he
  have hc := congrArg Ratio.c he
  simp only [dilate] at ha' hb hc
  have hu0 := (ha _ hu).re_ne_zero
  have hx0 := (ha _ hx).re_ne_zero
  have hv0 := (ha _ hv).re_ne_zero
  have hy0 := (ha _ hy).re_ne_zero
  have hux : u.re = x.re := by
    by_cases hpr : p.re = 0
    · have hpi : p.im ≠ 0 := fun hh => hp (Complex.ext hpr hh)
      rw [div_eq_div_iff hv0 hy0] at hb hc
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hu0 hpi) hy0)
      linear_combination -p.im*hb + x.re*hc
    exact mul_right_cancel₀ hpr ha'
  rw [hux,div_eq_div_iff hv0 hy0] at hb
  exact Prod.ext ((ha _ hu).eq (ha _ hx) hux) ((ha _ hv).eq (ha _ hy)
    (mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hx0)) hb.symm))

theorem dilate_at (ht : Hyp t) (hu : Hyp u) (hv : Hyp v) (hne : t.im ≠ p.im) :
    (dilate p (u,v)).At (u.re*t.re) (v.re*chart (-fan p t)) := by
  have hh := hyper_sample ht hu hne
  have hd : (dilate p (u,v)).b - (dilate p (u,v)).c * (u.re*t.re) =
      ((hyperGraph u p).b - (hyperGraph u p).c * (u.re*t.re)) / v.re := by
    simp only [dilate,hyperGraph,sub_div,div_mul_eq_mul_div]
  refine ⟨hh.nz,by rw [hd]; exact div_ne_zero hh.den hv.re_ne_zero,?_⟩
  rw [hd,mul_assoc,mul_div_assoc',mul_div_cancel₀ _ hv.re_ne_zero]
  exact hh.eq

theorem no_hyperbolic_exception (hg : General P) (hs : A ⊆ P) (ha : ∀ t ∈ A, Hyp t)
    (hn : 10^30 ≤ A.card) (hm : 10*(codes P).card ≤ 21*A.card)
    (hp : p ∈ P) (hp' : ¬Hyp p) (hp0 : p ≠ 0) : False := by
  let U := A.image re
  have hi : Set.InjOn re ↑A := fun _ hx _ hy => (ha _ hx).eq (ha _ hy)
  have hc : U.card = A.card := card_image_of_injOn hi
  have hl := card_le_card (codes_mono hs)
  have hx : (U*U).card ≤ 4*A.card := by
    apply chart_double (op := (· * ·)) (f := fun d => chart (-d))
      (fun _ h _ h' => (ha _ h).slope (ha _ h')) (by omega)
    intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact ⟨u,hu,v,hv,rfl⟩
  have hy : (U^3).card ≤ 64*A.card := by
    rw [← hc]
    refine third_product (card_pos.mp (by omega)) ?_ (by omega)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (ha _ hx).re_ne_zero
  have hi' : Set.InjOn im ↑A := fun _ hx _ hy => (ha _ hx).eq_of_im (ha _ hy)
  obtain ⟨T,ht,htc,he⟩ := overlap_many hg hs hp (fun h => hp' (ha _ h)) (hyper_lower ha) hm hi'
  let I := (A ×ˢ A).image (dilate p)
  have hI : A.card*A.card ≤ I.card := by
    unfold I
    rw [card_image_of_injOn (dilate_inj hp0 ha),card_product]
  have hgood : ∀ f ∈ I, f.Good := by
    intro f hf
    obtain ⟨⟨u,v⟩,him,rfl⟩ := mem_image.mp hf
    exact dilate_good hp' (ha _ (mem_product.mp him).1) (ha _ (mem_product.mp him).2)
  apply impossible (R := Ratio.realRel) hn hx hy hI _ (fun f _ => f.real_orderable)
    (Ratio.chart_rigid (F := id) Function.injective_id hgood)
  intro f hf
  obtain ⟨⟨u,v⟩,hi',rfl⟩ := mem_image.mp hf
  obtain ⟨hu,hv⟩ := mem_product.mp hi'
  apply hits_of_injection (f := fun t => (u.re*t.re,v.re*chart (-fan p t))) htc
  · intro t h
    rw [show 3 = (2:ℕ)+1 from rfl, pow_succ',sq]
    exact mem_product.mpr
      ⟨mul_mem_mul (mem_image_of_mem _ hu) (mem_image_of_mem _ (ht h)),
        mul_mem_mul (mem_image_of_mem _ hv) (hyper_chord ha (he _ h).2)⟩
  · exact fun _ h => dilate_at (ha _ (ht h)) (ha _ hu) (ha _ hv) (he _ h).1
  · intro a ha' b hb hab
    exact hi (ht ha') (ht hb) (mul_left_cancel₀ (ha _ hu).re_ne_zero
      (show u.re*a.re = u.re*b.re from congrArg Prod.fst hab))

end SecondGrid

end Directions
