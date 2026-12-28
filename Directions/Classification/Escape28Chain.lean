module

public import Directions.Occupancy.STRich
public import Directions.NearMinimum.WireCut

/-!
# Consecutive segments of an ordered subset of a regular point cloud
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28
open Directions.ST Wiring

variable {P X Y : Finset ℂ} {x y z : ℂ} {a b s t : ℝ} {e f : Seg}

/-- Every edge is consecutive in the ordering of the chosen representatives. -/
structure Link (X : Finset ℂ) (e : Seg) : Prop where
  left : e.a ∈ X
  right : e.b ∈ X
  start : Hit e.l e.a
  stop : Hit e.l e.b
  lt : e.a.re < e.b.re
  first : ∀ p ∈ X, e.a.re < p.re → e.b.re ≤ p.re

theorem Link.proper (he : Link X e) (hg : General P) (hs : X ⊆ P) :
    Proper P e := by
  refine ⟨hs he.left,hs he.right,he.start,he.stop,he.lt,?_⟩
  intro p hp h h₁
  by_contra! h₂
  have hd : e.a ≠ e.b := fun eq => he.lt.ne (congrArg Complex.re eq)
  have ha : e.a ≠ p := fun eq => h₁.ne (congrArg Complex.re eq)
  have hb : e.b ≠ p := fun eq => h₂.ne' (congrArg Complex.re eq)
  apply hg.turn_ne (hs he.left) (hs he.right) hp hd ha hb
  simp only [turn, det, sub_re, sub_im]
  have h₃ := he.start
  have h₄ := he.stop
  unfold Hit ST.val at h h₃ h₄
  rw [← h,← h₃,← h₄]
  ring

theorem Link.order (he : Link X e) (hf : Link X f) (hr : Set.InjOn Complex.re ↑X) :
    e = f ∨ e.b.re ≤ f.a.re ∨ f.b.re ≤ e.a.re := by
  rcases lt_trichotomy e.a.re f.a.re with h|h|h
  · exact Or.inr (Or.inl (he.first _ hf.left h))
  · have ha : e.a = f.a := hr he.left hf.left h
    have hb : e.b = f.b := hr he.right hf.right (le_antisymm
      (he.first _ hf.right (h.trans_lt hf.lt)) (hf.first _ he.right (h.symm.trans_lt he.lt)))
    have hl : e.l = f.l := line_unique he.start he.stop (ha.symm ▸ hf.start)
      (hb.symm ▸ hf.stop) (fun eq => he.lt.ne (congrArg Complex.re eq))
    exact Or.inl (Seg.ext hl ha hb)
  exact Or.inr (Or.inr (hf.first _ he.left h))

theorem Link.unique (he : Link X e) (hf : Link X f) (hr : Set.InjOn Complex.re ↑X)
    (h₁ : e.a.re < s) (h₂ : s < e.b.re) (h₃ : f.a.re < s) (h₄ : s < f.b.re) :
    e = f := by
  rcases he.order hf hr with h|h|h
  · exact h
  · exact False.elim (h.not_gt (h₃.trans h₂))
  exact False.elim (h.not_gt (h₁.trans h₄))

theorem next_link (hx : x ∈ X) (hy : y ∈ X) (hlt : x.re < y.re) :
    ∃ e, Link X e ∧ e.a = x := by
  let U := X.filter fun u => x.re < u.re
  obtain ⟨z,hz,hmin⟩ := exists_min_image U Complex.re ⟨y,mem_filter.mpr ⟨hy,hlt⟩⟩
  obtain ⟨hz,ht⟩ := mem_filter.mp hz
  let m := (z.im - x.im)/(z.re - x.re)
  let l : ℂ := ⟨m,m*x.re-x.im⟩
  have hv : m * (z.re-x.re) = z.im-x.im := div_mul_cancel₀ _ (sub_ne_zero.mpr ht.ne')
  have h₁ : Hit l x := by change m*x.re - (m*x.re-x.im) = x.im; ring
  have h₂ : Hit l z := by change m*z.re - (m*x.re-x.im) = z.im; linarith
  exact ⟨⟨l,x,z⟩,⟨hx,hz,h₁,h₂,ht,fun p hp h => hmin _ (mem_filter.mpr ⟨hp,h⟩)⟩,rfl⟩

theorem chain (hr : Set.InjOn Complex.re ↑X) :
    ∃ E : Finset Seg, (∀ e ∈ E, Link X e) ∧ X.card ≤ E.card + 1 := by
  rcases X.eq_empty_or_nonempty with h|h
  · exact ⟨∅,by simp,by simp [h]⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image X Complex.re h
  have hn : ∀ x ∈ X.erase y, ∃ e, Link X e ∧ e.a = x := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact next_link hx hy ((hmax x hx).lt_of_ne fun eq => hne (hr hx hy eq))
  let : Nonempty Seg := ⟨⟨0,0,0⟩⟩
  choose! f hf using hn
  have hi : Set.InjOn f ↑(X.erase y) := by
    intro x hx z hz h
    rw [← (hf x hx).2,← (hf z hz).2,h]
  refine ⟨(X.erase y).image f,?_,?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact (hf _ hp).1
  rw [card_image_of_injOn hi, card_erase_of_mem hy]
  omega

end Directions.BandGap.Escape28
