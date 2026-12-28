module

public import Directions.NearMinimum.HiddenNormals
public import Directions.Occupancy.ConvexTriangle

/-!
# Hull sizes for the unbounded conics
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace OpenConics

variable {P V : Finset ℂ} {a b c x y : ℂ}

theorem divide (ha : Hyp a) : a.im = 1/a.re :=
  (eq_div_iff ha.re_ne_zero).mpr ((mul_comm ..).trans ha)

theorem below (ha : Hyp a) (hb : Hyp b) (hp : 0 < a.re)
    (hs : a.re < b.re) (hr : c.re ≤ 0) (hi : c.im ≤ 0) : turn a b c < 0 := by
  have hp' := hp.trans hs
  have h : turn a b c = (b.re-a.re)*(c.im-1/a.re-(a.re-c.re)/(a.re*b.re)) := by
    simp only [turn,det,sub_re,sub_im,divide ha,divide hb]
    field_simp
    ring
  rw [h]
  apply mul_neg_of_pos_of_neg (sub_pos.mpr hs)
  exact sub_neg_of_lt (lt_trans (sub_neg.mpr (hi.trans_lt (by positivity)))
    (div_pos (sub_pos.mpr (hr.trans_lt hp)) (by positivity)))

theorem middle (ha : Hyp a) (hb : Hyp b) (hx : Hyp x)
    (hp : 0 < a.re) (hl : a.re < x.re) (hr : x.re < b.re) : 0 < turn b a x := by
  have hp' := hp.trans hl
  have hp'' := hp'.trans hr
  have he : turn b a x =
      (b.re-a.re)*(x.re-a.re)*(b.re-x.re)/(a.re*x.re*b.re) := by
    simp only [turn,det,sub_re,sub_im,divide ha,divide hb,divide hx]
    field_simp
    ring
  rw [he]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr (hl.trans hr)) (sub_pos.mpr hl))
    (sub_pos.mpr hr)) (by positivity)

theorem between (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (ha' : Hyp a) (hb' : Hyp b) (hx : Hyp x) (hp : 0 < a.re)
    (hl : a.re < x.re) (hr : x.re < b.re) (hc₁ : c.re ≤ 0) (hc₂ : c.im ≤ 0) :
    ¬Vertex P x := by
  refine triangle ha hc hb (fun e => hl.ne (congrArg Complex.re e)) ?_
    (middle ha' hb' hx hp hl hr) ?_
  · have he : turn c b x = -turn x b c := by simp only [turn,det,sub_re,sub_im];ring
    rw [he]
    exact neg_pos.mpr (below hx hb' (hp.trans hl) hr hc₁ hc₂)
  have he : turn a c x = -turn a x c := by simp only [turn,det,sub_re,sub_im];ring
  rw [he]
  exact neg_pos.mpr (below ha' hx hp hl hc₁ hc₂)


theorem branch (hg : General P) (h : ∀ y ∈ P, y = 0 ∨ Hyp y)
    (hk : 0 < (innerPoints P).card) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex P x)
    (hp : ∀ x ∈ V, 0 < x.re) : V.card ≤ 2 := by
  have ht (x : ℂ) (hx : x ∈ P) (hr : 0 < x.re) : Hyp x :=
    (h x hx).resolve_left (fun e => by rw [e,zero_re] at hr;exact lt_irrefl _ hr)
  obtain ⟨c,hc,hc'⟩ : ∃ c ∈ P, c.re ≤ 0 := by
    by_contra! hpos
    obtain ⟨x,hx⟩ := card_pos.mp hk
    have hm := (mem_inner.mp hx).1
    have hx' := hpos _ hm
    have hn : (⟨-1,-x.re^2⟩ : ℂ) ≠ 0 :=
      fun e => by have : (-1 : ℝ) = 0 := congrArg Complex.re e; norm_num at this
    apply inner_not_vertex hx
    apply Chord.vertex_axis hg hm hn
    intro y hy
    have hy' := hpos _ hy
    simp only [mul_re,conj_re,conj_im,divide (ht x hm hx'),divide (ht y hy hy')]
    field_simp
    nlinarith [sq_nonneg (x.re-y.re)]
  have hc'' : c.im ≤ 0 := by
    rcases h c hc with rfl | h'
    · exact le_rfl
    rw [divide h']
    exact div_nonpos_of_nonneg_of_nonpos zero_le_one hc'
  by_cases hn : V.Nonempty
  · obtain ⟨a,ha,hmin⟩ := exists_min_image V Complex.re hn
    obtain ⟨b,hb,hmax⟩ := exists_max_image V Complex.re hn
    have H (x) (hx : x ∈ V) := ht x (hs hx) (hp x hx)
    have : V ⊆ {a,b} := by
      intro x hx
      simp only [mem_insert,mem_singleton]
      rcases (hmin _ hx).eq_or_lt with hl|hl
      · exact Or.inl ((H _ hx).eq (H _ ha) hl.symm)
      rcases (hmax _ hx).eq_or_lt with hr|hr
      · exact Or.inr ((H _ hx).eq (H _ hb) hr)
      exact (between (hs ha) (hs hb) hc (H _ ha) (H _ hb) (H _ hx)
        (hp _ ha) hl hr hc' hc'' (hv _ hx)).elim
    exact (card_le_card this).trans card_le_two
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty];decide


/-- At most two extreme points on each branch, plus the possible centre. -/
theorem hyperbola (hg : General P) (hn : 3 ≤ P.card)
    (h : ∀ y ∈ P, y = 0 ∨ Hyp y) (hk : 0 < (innerPoints P).card) :
    P.card ≤ (innerPoints P).card + 5 := by
  let V := P \ innerPoints P
  have hs : V ⊆ P := sdiff_subset
  have hv (x : ℂ) (hx : x ∈ V) : Vertex P x :=
    hg.vertex_of_not_interior (hs hx)
      (fun e => (mem_sdiff.mp hx).2 (mem_inner.mpr ⟨hs hx,e⟩)) (hg.hull_interior hn)
  let A := V.filter (0 < ·.re)
  let B := V.filter (·.re < 0)
  have hA : A.card ≤ 2 := branch hg h hk ((filter_subset _ V).trans hs)
    (fun _ hx => hv _ (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
  let F := multiplyBy (-1) (by norm_num)
  have hf (x : ℂ) : F x = -x := by simp [F]
  have hB : B.card ≤ 2 := by
    rw [←card_image_of_injective _ F.injective]
    apply branch (hg.image_affine F) _ (by rwa [card_inner_image])
      (image_mono F ((filter_subset _ V).trans hs))
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (vertex_iff F).mpr (hv _ (mem_filter.mp hy).1)
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [hf,neg_re]
      exact neg_pos.mpr (mem_filter.mp hy).2
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [hf]
    exact (h y hy).imp (fun e => by rw [e,neg_zero]) Hyp.neg
  have hsub : V ⊆ insert 0 (A ∪ B) := by
    intro x hx
    rcases lt_trichotomy 0 x.re with h'|h'|h'
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hx,h'⟩))
    · exact mem_insert.mpr (Or.inl ((h x (hs hx)).resolve_right fun e => e.re_ne_zero h'.symm))
    exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hx,h'⟩))
  have hw := (card_le_card hsub).trans (card_insert_le ..)
  have hw' := card_union_le A B
  have hc : V.card + (innerPoints P).card = P.card :=
    card_sdiff_add_card_eq_card (show innerPoints P ⊆ P from fun _ hx => (mem_inner.mp hx).1)
  omega

theorem parabola (hg : General P) (h : ∀ x ∈ P, Par x) : (innerPoints P).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have hm := (mem_inner.mp hx).1
  have hn : (⟨2*x.re,-1⟩ : ℂ) ≠ 0 :=
    fun e => by have : (-1 : ℝ) = 0 := congrArg Complex.im e;norm_num at this
  apply inner_not_vertex hx
  apply Chord.vertex_axis hg hm hn
  intro y hy
  simp only [mul_re,conj_re,conj_im]
  unfold Par at h
  rw [h _ hm,h _ hy]
  nlinarith [sq_nonneg (x.re-y.re)]

theorem outlying (hg : General P) (ha : Alternatives P)
    (hk : 2 ≤ (innerPoints P).card) (hn : (innerPoints P).card+6 ≤ P.card) :
    ∃ p h, Outlying P p h := by
  rcases ha with h|h|h|h
  · have he : EllipseOrCentre P := ⟨AffineEquiv.refl ℝ ℂ,fun _ hx => h _ hx⟩
    have := inner_at_most_one he
    omega
  · have := parabola hg h
    omega
  · have := hyperbola hg (by omega) h (by omega)
    omega
  exact h

end OpenConics

end Directions
