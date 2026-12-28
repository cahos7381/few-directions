module

public import Directions.NearMinimum.LinearOpen

/-!
# Double fan intersections on parabolas and hyperbolas
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Grid

variable {A T : Finset ℂ} {p q : ℂ} {x y : ℂ → ℂ} {D : ℕ}

theorem Label.eq (hx : Label T A p x) (hy : Label T A q y) (t) (ht : t ∈ T) :
    fan p (x t) = fan q (y t) := (hx t ht).2.trans (hy t ht).2.symm

theorem para_twelve (ha : ∀ t ∈ A, Par t) (hp : ¬Par p) (hq : ¬Par q) (hne : p ≠ q)
    (hx : Label T A p x) (hy : Label T A q y)
    (a b : Pt) (hab : a ≠ b) (J : Finset (ℂ × ℂ)) (hj : J ⊆ A ×ˢ A)
    (hh : ∀ i ∈ J, Track T x y (·+·) i a ∧ Track T x y (·+·) i b) : J.card ≤ 12 := by
  obtain ⟨d,hd⟩ := samples (fun i hi => (hh i hi).1)
  obtain ⟨d',hd'⟩ := samples (fun i hi => (hh i hi).2)
  have h := para_frame ha
  rcases J.eq_empty_or_nonempty with hJ | ⟨i,hi⟩
  · simp [hJ]
  obtain ⟨hu,hv⟩ := hd.diff h hx hy hj hd' hab hi
  have he (t) (ht : t ∈ T) := ParaEq.parallel hp hq (ha _ (hx _ ht).1) (ha _ (hy _ ht).1)
    (hx.eq hy _ ht)
  refine ParaEq.few (x := fun i => (x (d i)).re) (y := fun i => (y (d i)).re)
    hp hne (sub_ne_zero.mpr hu.symm) (sub_ne_zero.mpr hv.symm)
    (hd.inj h hx hy hj) (fun _ hj' => he _ (hd.mem _ hj')) ?_
  intro j hj'
  have h₁ : (x (d j)).re + (b.1-a.1) = (x (d' j)).re := by
    linear_combination hd.first j hj' - hd'.first j hj'
  have h₂ : (y (d j)).re + (b.2-a.2) = (y (d' j)).re := by
    linear_combination hd.second j hj' - hd'.second j hj'
  rw [h₁,h₂]
  exact he _ (hd'.mem _ hj')

theorem shared_parabola (h : Size D A.card (codes A).card)
    (ha : ∀ t ∈ A, Par t) (hp : ¬Par p) (hq : ¬Par q) (hne : p ≠ q) :
    8*D^2*(shared A p q).card ≤ (codes A).card := by
  obtain ⟨x,y,hx,hy⟩ := share A p q
  exact h.pairs (U := (codes A).image chart) card_image_le
    (fun hc _ hl _ hi => (para_frame ha).cells (fun hp' => hp (ha _ hp')) hx hy hc hl hi)
    (para_twelve ha hp hq hne hx hy)

theorem hyper_twelve (ha : ∀ t ∈ A, Hyp t) (hp : ¬Hyp p) (hq : ¬Hyp q)
    (hor : HyperEq.Ordered p q) (hne : p ≠ q) (hne' : p ≠ -q)
    (hx : Label T A p x) (hy : Label T A q y)
    (a b : Pt) (hab : a ≠ b) (J : Finset (ℂ × ℂ)) (hj : J ⊆ A ×ˢ A)
    (hh : ∀ i ∈ J, Track T x y (·*·) i a ∧ Track T x y (·*·) i b) : J.card ≤ 12 := by
  obtain ⟨d,hd⟩ := samples (fun i hi => (hh i hi).1)
  obtain ⟨d',hd'⟩ := samples (fun i hi => (hh i hi).2)
  have h := hyper_frame ha
  rcases J.eq_empty_or_nonempty with hJ | ⟨i,hi⟩
  · simp [hJ]
  obtain ⟨hu,hv⟩ := hd.diff h hx hy hj hd' hab hi
  have he (t) (ht : t ∈ T) := HyperEq.parallel hp hq (ha _ (hx _ ht).1) (ha _ (hy _ ht).1)
    (hx.eq hy _ ht)
  have hx' (t) (ht : t ∈ T) := (ha _ (hx t ht).1).re_ne_zero
  have hy' (t) (ht : t ∈ T) := (ha _ (hy t ht).1).re_ne_zero
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp (hj hi)
  have ha₁ : a.1 ≠ 0 := (hd.first i hi) ▸
    mul_ne_zero (ha _ hi₁).re_ne_zero (hx' _ (hd.mem i hi))
  have ha₂ : a.2 ≠ 0 := (hd.second i hi) ▸
    mul_ne_zero (ha _ hi₂).re_ne_zero (hy' _ (hd.mem i hi))
  have hb₁ : b.1 ≠ 0 := (hd'.first i hi) ▸
    mul_ne_zero (ha _ hi₁).re_ne_zero (hx' _ (hd'.mem i hi))
  refine HyperEq.few (x := fun i => (x (d i)).re) (y := fun i => (y (d i)).re)
    (u := b.1 / a.1) (v := b.2 / a.2) hor hq hne hne' (div_ne_zero hb₁ ha₁)
    (fun hh => hu ((div_eq_one_iff_eq ha₁).mp hh).symm)
    (fun hh => hv ((div_eq_one_iff_eq ha₂).mp hh).symm)
    (fun _ hj' => hx' _ (hd.mem _ hj')) (fun _ hj' => hy' _ (hd.mem _ hj'))
    (hd.inj h hx hy hj) (fun _ hj' => he _ (hd.mem _ hj')) ?_
  intro j hj'
  have h₁ : b.1/a.1 * (x (d j)).re = (x (d' j)).re := by
    rw [div_mul_eq_mul_div,div_eq_iff ha₁,←hd.first j hj',←hd'.first j hj']
    ring
  have h₂ : b.2/a.2 * (y (d j)).re = (y (d' j)).re := by
    rw [div_mul_eq_mul_div,div_eq_iff ha₂,←hd.second j hj',←hd'.second j hj']
    ring
  rw [h₁,h₂]
  exact he _ (hd'.mem _ hj')

theorem hyper_forward (h : Size D A.card (codes A).card)
    (ha : ∀ t ∈ A, Hyp t) (hp : ¬Hyp p) (hq : ¬Hyp q)
    (hor : HyperEq.Ordered p q) (hne : p ≠ q) (hne' : p ≠ -q) :
    8*D^2*(shared A p q).card ≤ (codes A).card := by
  obtain ⟨x,y,hx,hy⟩ := share A p q
  exact h.pairs (U := (codes A).image fun d => chart (-d)) card_image_le
    (fun hc _ hl _ hi => (hyper_frame ha).cells (fun hp' => hp (ha _ hp')) hx hy hc hl hi)
    (hyper_twelve ha hp hq hor hne hne' hx hy)

theorem shared_hyperbola (h : Size D A.card (codes A).card)
    (ha : ∀ t ∈ A, Hyp t) (hp : ¬Hyp p) (hq : ¬Hyp q)
    (hp' : p ≠ 0) (hq' : q ≠ 0) (hne : p ≠ q) (hne' : p ≠ -q) :
    8*D^2*(shared A p q).card ≤ (codes A).card := by
  rcases HyperEq.order hp' hq' with hor|hor
  · exact hyper_forward h ha hp hq hor hne hne'
  rw [shared,inter_comm]
  exact hyper_forward h ha hq hp hor hne.symm (fun he => hne' (by rw [he,neg_neg]))

end LinearBound

end Directions
