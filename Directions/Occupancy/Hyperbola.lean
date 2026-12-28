module

public import Directions.Occupancy.Exceptions
public import Directions.Occupancy.Fan

/-!
# The first grid on a hyperbola

In the coordinates xy=1, use negative reciprocal slopes on both axes.
This gives the same rational family as the circle, this time over ℝ.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Grid

def Hyp (t : ℂ) : Prop := t.re * t.im = 1

variable {A B P : Finset ℂ} {t u p q : ℂ} {C : ℕ}

theorem Hyp.re_ne_zero (ht : Hyp t) : t.re ≠ 0 :=
  fun he => zero_ne_one ((zero_mul t.im).symm.trans (he ▸ ht : 0 * t.im = 1))

theorem Hyp.im_ne_zero (ht : Hyp t) : t.im ≠ 0 := by
  intro he
  unfold Hyp at ht
  simp [he] at ht

theorem Hyp.eq (ht : Hyp t) (hu : Hyp u) (he : t.re = u.re) : t = u := by
  apply Complex.ext he
  apply mul_left_cancel₀ ht.re_ne_zero
  exact ht.trans ((he.symm ▸ hu : t.re * u.im = 1).symm)

theorem Hyp.eq_of_im (ht : Hyp t) (hu : Hyp u) (he : t.im = u.im) : t = u := by
  refine Complex.ext ?_ he
  apply mul_right_cancel₀ ht.im_ne_zero
  exact ht.trans ((he.symm ▸ hu : u.re * t.im = 1).symm)

theorem Hyp.neg (ht : Hyp t) : Hyp (-t) := by
  rwa [Hyp, neg_re, neg_im, neg_mul_neg]

theorem Hyp.slope (ht : Hyp t) (hu : Hyp u) (hne : t ≠ u) :
    chart (-code (t - u)) = t.re * u.re := by
  have hn : t.im - u.im ≠ 0 := sub_ne_zero.mpr fun he => hne (ht.eq_of_im hu he)
  rw [chart_inverse_slope (show (t - u).im ≠ 0 from hn), sub_re, sub_im, div_eq_iff hn]
  unfold Hyp at ht hu
  linear_combination t.re * hu - u.re * ht

def hyperGraph (u p : ℂ) : Ratio ℝ :=
  ⟨u.re * p.re, -(u.re ^ 2), -(u.re * p.im)⟩

theorem hyper_good (hu : Hyp u) (hp : ¬Hyp p) : (hyperGraph u p).Good := by
  intro he
  apply hp
  unfold Hyp
  apply mul_left_cancel₀ (pow_ne_zero 2 hu.re_ne_zero)
  simp only [hyperGraph] at he
  linear_combination he

theorem hyper_same (ht : Hyp t) (hu : Hyp u) (he : hyperGraph t p = hyperGraph u q) :
    (u, q) = (t, p) ∨ (u, q) = (-t, -p) := by
  have ha := congrArg Ratio.a he
  have hb := congrArg Ratio.b he
  have hc := congrArg Ratio.c he
  simp only [hyperGraph, neg_inj] at ha hb hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb.symm with hr | hr
  · have := hu.eq ht hr
    subst u
    exact Or.inl (Prod.ext rfl (Complex.ext (mul_left_cancel₀ ht.re_ne_zero ha.symm)
      (mul_left_cancel₀ ht.re_ne_zero hc.symm)))
  · have htu := hu.eq ht.neg (by rwa [neg_re])
    rw [hr, neg_mul] at ha hc
    refine Or.inr (Prod.ext htu (Complex.ext ?_ ?_))
    · rw [neg_re]
      exact mul_left_cancel₀ ht.re_ne_zero (by rw [mul_neg, ha, neg_neg])
    · rw [neg_im]
      exact mul_left_cancel₀ ht.re_ne_zero (by rw [mul_neg, hc, neg_neg])

theorem hyper_sample (ht : Hyp t) (hu : Hyp u) (hp : t.im ≠ p.im) :
    (hyperGraph u p).At (u.re * t.re) (chart (-code (t - p))) := by
  have hn := sub_ne_zero.mpr hp
  have hd : -(u.re ^ 2) - -(u.re * p.im) * (u.re * t.re) =
      -(u.re ^ 2) * t.re * (t.im - p.im) := by
    unfold Hyp at ht
    linear_combination u.re ^ 2 * ht
  rw [chart_inverse_slope (show (t - p).im ≠ 0 from hn), sub_re, sub_im]
  refine ⟨mul_ne_zero hu.re_ne_zero ht.re_ne_zero, ?_, ?_⟩
  · simp only [hyperGraph, hd]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hu.re_ne_zero))
      ht.re_ne_zero) hn
  · simp only [hyperGraph, hd]
    rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hn]
    ring

def inverseAxis (P : Finset ℂ) := ((codes P).image (-·)).image chart

theorem hyper_hits (hs : A ⊆ P) (ha : ∀ x ∈ A, Hyp x) (hu : u ∈ A)
    (hp : p ∈ P) (he : ¬Hyp p) :
    Hits (hyperGraph u p).realRel (inverseAxis P) (inverseAxis P) (A.card - 3) := by
  have hinj : Set.InjOn Complex.im ↑(A.erase u) :=
    fun _ ht _ hw => (ha _ (mem_erase.mp ht).2).eq_of_im (ha _ (mem_erase.mp hw).2)
  obtain ⟨D, hd, hc, hn⟩ := avoid_value hinj p.im
  have ht : D ⊆ A := hd.trans (erase_subset ..)
  apply hits_of_injection (D := D) (f := fun t => (u.re * t.re, chart (-code (t - p))))
    (by rw [card_erase_of_mem hu] at hc; omega)
  · intro t h
    have hne := (mem_erase.mp (hd h)).1
    have htp : t ≠ p := fun e => he (e ▸ ha _ (ht h))
    refine mem_product.mpr ⟨?_, mem_image_of_mem _
      (mem_image_of_mem _ (code_sub_mem (hs (ht h)) hp htp))⟩
    exact mem_image.mpr ⟨_, mem_image_of_mem _ (code_sub_mem (hs hu) (hs (ht h)) hne.symm),
      (ha _ hu).slope (ha _ (ht h)) hne.symm⟩
  · exact fun _ h => hyper_sample (ha _ (ht h)) (ha _ hu) (hn _ h)
  · intro x hx y hy hxy
    exact (ha _ (ht hx)).eq (ha _ (ht hy)) (mul_left_cancel₀ (ha _ hu).re_ne_zero
      (show u.re * x.re = u.re * y.re from congrArg Prod.fst hxy))

theorem hyperbola_exception_bound (hc : 0 < C)
    (hs : A ⊆ P) (hb : B ⊆ P) (hu : ∀ t ∈ A, Hyp t) (he : ∀ p ∈ B, ¬Hyp p)
    (ha : 512 ≤ A.card) (hn : P.card ≤ C * A.card)
    (hm : (codes P).card ≤ 2 * P.card) : B.card ≤ exceptionBound C := by
  let F (x : ℂ × ℂ) := hyperGraph x.1 x.2
  let I := (A ×ˢ B).image F
  have hi : A.card * B.card ≤ 2 * I.card := by
    rw [← card_product]
    exact at_most_two (fun x => (-x.1, -x.2))
      (fun _ hx _ hy h => hyper_same (hu _ (mem_product.mp hx).1)
        (hu _ (mem_product.mp hy).1) h)
  have good : ∀ f ∈ I, f.Good := by
    intro f hf
    obtain ⟨⟨u, p⟩, hx, rfl⟩ := mem_image.mp hf
    exact hyper_good (hu _ (mem_product.mp hx).1) (he _ (mem_product.mp hx).2)
  have haxis : (inverseAxis P).card ≤ (codes P).card := card_image_le.trans card_image_le
  refine exceptions (R := Ratio.realRel) hc ha hn hm haxis haxis hi ?_
    (fun f _ => f.real_orderable) (Ratio.chart_rigid (F := id) Function.injective_id good)
  intro f hf
  obtain ⟨⟨u, p⟩, hx, rfl⟩ := mem_image.mp hf
  obtain ⟨hu', hp⟩ := mem_product.mp hx
  exact hyper_hits hs hu hu' (hb hp) (he _ hp)

end Directions
