module

public import Directions.Occupancy.VisibleArc
public import Directions.Occupancy.NormalForm

/-!
# At least half the points on a real conic can be chosen in convex position
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

variable {A P S : Finset ℂ} {x y : ℂ}

theorem unit_vertices (hg : General P) (h : ∀ p ∈ P, ‖p‖ = 1) (hx : x ∈ P) :
    Vertex P x := by
  have hn : x ≠ 0 := by
    intro he
    have := h x hx
    rw [he,norm_zero] at this
    norm_num at this
  apply Chord.vertex_axis hg hx hn
  intro y hy
  apply (re_le_norm _).trans
  rw [norm_mul,norm_conj,h _ hx,h _ hy,mul_conj,ofReal_re,normSq_eq_norm_sq,h _ hx]
  norm_num

theorem par_vertices (hg : General P) (h : ∀ p ∈ P, Par p) (hx : x ∈ P) :
    Vertex P x := by
  have hn : (⟨2*x.re,-1⟩ : ℂ) ≠ 0 :=
    fun e => by have : (-1 : ℝ) = 0 := congrArg Complex.im e;norm_num at this
  apply Chord.vertex_axis hg hx hn
  intro y hy
  simp only [mul_re,conj_re,conj_im]
  unfold Par at h
  rw [h _ hx,h _ hy]
  nlinarith [sq_nonneg (x.re-y.re)]

theorem hyp_form (hx : Hyp x) (hy : Hyp y) :
    y.re*((y.re+x.re^2*y.im)-(x.re+x.re^2*x.im)) = (x.re-y.re)^2 := by
  unfold Hyp at hx hy
  linear_combination x.re^2*hy-x.re*y.re*hx

theorem hyp_branch (hg : General P) (h : ∀ p ∈ P, Hyp p)
    (hs : (∀ p ∈ P, 0 < p.re) ∨ (∀ p ∈ P, p.re < 0)) (hx : x ∈ P) : Vertex P x := by
  rcases hs with hs|hs
  · have hn : (⟨-1,-x.re^2⟩ : ℂ) ≠ 0 :=
      fun e => by have : (-1:ℝ) = 0 := congrArg Complex.re e; norm_num at this
    apply Chord.vertex_axis hg hx hn
    intro y hy
    have hh := hyp_form (h _ hx) (h _ hy)
    have hi := nonneg_of_mul_nonneg_right (hh.symm ▸ sq_nonneg (x.re-y.re) :
      0 ≤ y.re*((y.re+x.re^2*y.im)-(x.re+x.re^2*x.im))) (hs _ hy)
    simp only [mul_re,conj_re,conj_im]
    linarith
  have hn : (⟨1,x.re^2⟩ : ℂ) ≠ 0 :=
    fun e => one_ne_zero (congrArg Complex.re e)
  apply Chord.vertex_axis hg hx hn
  intro y hy
  have hh := hyp_form (h _ hx) (h _ hy)
  have hi : (y.re+x.re^2*y.im)-(x.re+x.re^2*x.im) ≤ 0 := by
    by_contra! ht
    exact (sq_nonneg _).not_gt (hh ▸ mul_neg_of_neg_of_pos (hs _ hy) ht)
  simp only [mul_re,conj_re,conj_im]
  linarith


theorem hyp_select (A : Finset ℂ) (F : PlaneMap) (h : ∀ x ∈ A, Hyp (F x)) :
    ∃ V ⊆ A, A.card ≤ 2*V.card ∧
      ((∀ x ∈ V, 0 < (F x).re) ∨ (∀ x ∈ V, (F x).re < 0)) := by
  let V := A.filter fun x => 0 < (F x).re
  let W := A.filter fun x => ¬ 0 < (F x).re
  have he : V.card+W.card = A.card := card_filter_add_card_filter_not ..
  by_cases hv : A.card ≤ 2*V.card
  · exact ⟨V,filter_subset ..,hv,Or.inl (fun _ hx => (mem_filter.mp hx).2)⟩
  refine ⟨W,filter_subset ..,by omega,Or.inr ?_⟩
  intro x hx
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  exact lt_of_le_of_ne (le_of_not_gt hh) (h _ hx).re_ne_zero

theorem half_conic (hg : General A) (ha : 5 ≤ A.card) (he : OnConic A) :
    ∃ V ⊆ A, A.card ≤ 2*V.card ∧ ∀ x ∈ V, Vertex V x := by
  rcases NormalConic.of_onConic hg ha he with ⟨F,h⟩|⟨F,h|h⟩
  · have hu : ∀ x ∈ A.image F, ‖x‖ = 1 := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact h _ hy
    exact ⟨A,Subset.rfl,by omega,fun x hx => (vertex_iff F).mp
      (unit_vertices (hg.image_affine F) hu (mem_image_of_mem F hx))⟩
  · have hu : ∀ x ∈ A.image F, Par x := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact h _ hy
    exact ⟨A,Subset.rfl,by omega,fun x hx => (vertex_iff F).mp
      (par_vertices (hg.image_affine F) hu (mem_image_of_mem F hx))⟩
  obtain ⟨V,hv,hc,hv'⟩ := hyp_select A F h
  have ht : ∀ x ∈ V.image F, Hyp x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact h _ (hv hy)
  have hl : (∀ x ∈ V.image F, 0 < x.re) ∨ (∀ x ∈ V.image F, x.re < 0) := by
    rcases hv' with h|h
    · exact Or.inl (by simpa using h)
    exact Or.inr (by simpa using h)
  exact ⟨V,hv,hc,fun x hx => (vertex_iff F).mp
    (hyp_branch ((hg.mono hv).image_affine F) ht hl (mem_image_of_mem F hx))⟩

end Views

end Directions
