module

public import Directions.Occupancy.SecondGrid

/-!
# Excluding a single exception to a large parabola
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

theorem para_chord (ha : ∀ x ∈ A, Par x) (hd : d ∈ codes A) :
    chart d ∈ A.image re + A.image re := by
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
  rw [(ha _ hx).slope (ha _ hy) hne]
  exact add_mem_add (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

def shift (p : ℂ) (i : ℂ × ℂ) : Parabolic :=
  ⟨-2*i.1.re + i.2.re, i.1.re^2 - p.im - i.2.re*(i.1.re+p.re), i.1.re+p.re⟩

theorem shift_good (hp : ¬Par p) (i : ℂ × ℂ) : (shift p i).Good := by
  intro he
  apply hp
  unfold Par
  simp only [shift] at he
  linear_combination -he

theorem shift_inj (p : ℂ) (ha : ∀ x ∈ A, Par x) : Set.InjOn (shift p) ↑(A ×ˢ A) := by
  rintro ⟨u,v⟩ h ⟨x,y⟩ h' he
  obtain ⟨hu,hv⟩ := mem_product.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h'
  have ha' := congrArg Parabolic.a he
  have hc := congrArg Parabolic.c he
  simp only [shift] at ha' hc
  exact Prod.ext ((ha _ hu).eq (ha _ hx) (by linarith))
    ((ha _ hv).eq (ha _ hy) (by linarith))

theorem shift_at (ht : Par t) (u v : ℂ) (hne : t.re ≠ p.re) :
    (shift p (u,v)).At (u.re+t.re,v.re+chart (fan p t)) := by
  have hh := para_sample ht u hne
  refine ⟨?_,?_⟩
  · simp only [shift,add_sub_add_left_eq_sub]
    exact sub_ne_zero.mpr hne
  · have := hh.eq
    simp only [paraGraph] at this
    simp only [shift,fan]
    linear_combination this

theorem no_parabolic_exception (hg : General P) (hs : A ⊆ P) (ha : ∀ t ∈ A, Par t)
    (hn : 10^30 ≤ A.card) (hm : 10*(codes P).card ≤ 21*A.card)
    (hp : p ∈ P) (hp' : ¬Par p) : False := by
  let U := A.image re
  have hi : Set.InjOn re ↑A := fun _ hx _ hy => (ha _ hx).eq (ha _ hy)
  have hc : U.card = A.card := card_image_of_injOn hi
  have hl := card_le_card (codes_mono hs)
  have hx : (U+U).card ≤ 4*A.card := by
    apply chart_double (op := (· + ·)) (f := chart)
      (fun _ h _ h' => (ha _ h).slope (ha _ h')) (by omega)
    intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact ⟨u,hu,v,hv,rfl⟩
  have hy : (3 • U).card ≤ 64*A.card := by
    rw [← hc]
    exact third_sum (card_pos.mp (by omega)) (by omega)
  obtain ⟨T,ht,htc,he⟩ := overlap_many hg hs hp (fun h => hp' (ha _ h)) ((para_lower ha).trans (by omega)) hm hi
  let I := (A ×ˢ A).image (shift p)
  have hI : A.card*A.card ≤ I.card := by
    unfold I
    rw [card_image_of_injOn (shift_inj p ha),card_product]
  have hgood : ∀ f ∈ I, f.Good := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact shift_good hp' _
  apply impossible (R := Parabolic.At) hn hx hy hI _ (fun f _ => f.orderable)
    (Parabolic.rigid hgood)
  intro f hf
  obtain ⟨⟨u,v⟩,hi',rfl⟩ := mem_image.mp hf
  obtain ⟨hu,hv⟩ := mem_product.mp hi'
  apply hits_of_injection (f := fun t => (u.re+t.re,v.re+chart (fan p t))) htc
  · intro t h
    rw [three_nsmul]
    exact mem_product.mpr
      ⟨add_mem_add (mem_image_of_mem _ hu) (mem_image_of_mem _ (ht h)),
        add_mem_add (mem_image_of_mem _ hv) (para_chord ha (he _ h).2)⟩
  · exact fun _ h => shift_at (ha _ (ht h)) _ _ (he _ h).1
  · intro a ha' b hb hab
    exact hi (ht ha') (ht hb) (add_left_cancel
      (show u.re+a.re = u.re+b.re from congrArg Prod.fst hab))

end SecondGrid

end Directions
