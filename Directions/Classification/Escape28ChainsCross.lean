module

public import Directions.Classification.Escape28Chain

/-!
# At most one crossing for two chains with separated chord slopes

The alternate certificate is separation by a line, used for parallel strips.
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28
open Directions.ST

variable {X Y : Finset ℂ} {a b s t : ℝ} {e f g h : Seg}

def coord (a b : ℝ) (p : ℂ) := a*p.re + b*p.im

theorem neg_coord (a b : ℝ) (p : ℂ) : coord (-a) (-b) p = -coord a b p := by
  unfold coord
  ring

def along (e : Seg) (t : ℝ) : ℂ := ⟨t,ST.val e.l t⟩

theorem Link.at_start (he : Link X e) : along e e.a.re = e.a :=
  Complex.ext rfl he.start

theorem Link.at_stop (he : Link X e) : along e e.b.re = e.b :=
  Complex.ext rfl he.stop

theorem along_diff (a b : ℝ) (e : Seg) (s t : ℝ) :
    coord a b (along e t) - coord a b (along e s) = (a + b*e.l.re)*(t-s) := by
  simp only [coord,along,ST.val]
  ring

/-- Strict increase of one fixed linear functional along every chord. -/
def Climb (X : Finset ℂ) (a b : ℝ) :=
  ∀ p ∈ X, ∀ q ∈ X, p.re < q.re → coord a b p < coord a b q

/-- Either a separating strip boundary, or strictly separated slopes. -/
def Apart (X Y : Finset ℂ) :=
  (∃ a b, ∀ p ∈ X, ∀ q ∈ Y, coord a b p < coord a b q) ∨
  (∃ a b, Climb X a b ∧ Climb Y (-a) (-b))

theorem Link.bounds (he : Link X e) (hs : e.a.re < s) (ht : s < e.b.re) (a b : ℝ) :
    (∃ p ∈ X, coord a b p ≤ coord a b (along e s)) ∧
    (∃ q ∈ X, coord a b (along e s) ≤ coord a b q) := by
  have hl := along_diff a b e e.a.re s
  have hr := along_diff a b e s e.b.re
  rw [he.at_start] at hl
  rw [he.at_stop] at hr
  rcases le_total 0 (a+b*e.l.re) with h|h
  · exact ⟨⟨_,he.left,sub_nonneg.mp (hl.ge.trans' (mul_nonneg h (sub_nonneg.mpr hs.le)))⟩,
      ⟨_,he.right,sub_nonneg.mp (hr.ge.trans' (mul_nonneg h (sub_nonneg.mpr ht.le)))⟩⟩
  · exact ⟨⟨_,he.right,sub_nonpos.mp (hr.le.trans
        (mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr ht.le)))⟩,
      ⟨_,he.left,sub_nonpos.mp (hl.le.trans
        (mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hs.le)))⟩⟩

theorem Climb.segment (hc : Climb X a b) (he : Link X e) (hst : s < t) :
    coord a b (along e s) < coord a b (along e t) := by
  have ha := hc _ he.left _ he.right he.lt
  have hl := along_diff a b e e.a.re e.b.re
  rw [he.at_start,he.at_stop] at hl
  have hp := pos_of_mul_pos_left (hl ▸ sub_pos.mpr ha) (sub_nonneg.mpr he.lt.le)
  rw [← sub_pos,along_diff]
  exact mul_pos hp (sub_pos.mpr hst)

theorem Climb.chord (hc : Climb X a b) (hr : Set.InjOn Complex.re ↑X)
    (he : Link X e) (hg : Link X g) (hs : e.a.re < s) (hs' : s < e.b.re)
    (ht : g.a.re < t) (ht' : t < g.b.re) (hst : s < t) :
    coord a b (along e s) < coord a b (along g t) := by
  rcases he.order hg hr with h|h|h
  · subst g
    exact hc.segment he hst
  · have h₁ := hc.segment he hs'
    have h₂ := hc.segment hg ht
    rw [he.at_stop] at h₁
    rw [hg.at_start] at h₂
    exact h₁.trans_le (le_trans (by
      rcases h.eq_or_lt with h|h
      · exact le_of_eq (congrArg _ (hr he.right hg.left h))
      · exact (hc _ he.right _ hg.left h).le) h₂.le)
  exact False.elim (h.not_gt (hs.trans (hst.trans ht')))

theorem Apart.exclusive (ha : Apart X Y) (he : Link X e) (hf : Link Y e) : False := by
  rcases ha with ⟨a,b,h⟩|⟨a,b,h,h'⟩
  · exact (lt_irrefl _) (h _ he.left _ hf.left)
  · have hw := h' _ hf.left _ hf.right hf.lt
    rw [neg_coord,neg_coord,neg_lt_neg_iff] at hw
    exact hw.not_ge (h _ he.left _ he.right he.lt).le

theorem Apart.once (ha : Apart X Y) (hx : Set.InjOn Complex.re ↑X)
    (hy : Set.InjOn Complex.re ↑Y)
    (he : Link X e) (hf : Link Y f) (hg : Link X g) (hh : Link Y h)
    (hc : Across e f) (hd : Across g h) : e = g ∧ f = h := by
  obtain ⟨_,s,hs,s₁,s₂,s₃,s₄⟩ := hc
  obtain ⟨_,t,ht,t₁,t₂,t₃,t₄⟩ := hd
  have hs' : along e s = along f s := Complex.ext rfl hs
  have ht' : along g t = along h t := Complex.ext rfl ht
  rcases ha with ⟨a,b,hw⟩|⟨a,b,hu,hv⟩
  · obtain ⟨p,hp,hp'⟩ := (he.bounds s₁ s₂ a b).2
    obtain ⟨q,hq,hq'⟩ := (hf.bounds s₃ s₄ a b).1
    rw [← hs'] at hq'
    exact False.elim ((hw _ hp _ hq).not_ge (hq'.trans hp'))
  · rcases lt_trichotomy s t with H|H|H
    · have hu' := hu.chord hx he hg s₁ s₂ t₁ t₂ H
      have hv' := hv.chord hy hf hh s₃ s₄ t₃ t₄ H
      rw [← hs',← ht',neg_coord,neg_coord,neg_lt_neg_iff] at hv'
      exact False.elim (hu'.not_ge hv'.le)
    · subst t
      exact ⟨he.unique hg hx s₁ s₂ t₁ t₂,hf.unique hh hy s₃ s₄ t₃ t₄⟩
    · have hu' := hu.chord hx hg he t₁ t₂ s₁ s₂ H
      have hv' := hv.chord hy hh hf t₃ t₄ s₃ s₄ H
      rw [← hs',← ht',neg_coord,neg_coord,neg_lt_neg_iff] at hv'
      exact False.elim (hu'.not_ge hv'.le)

end Directions.BandGap.Escape28
