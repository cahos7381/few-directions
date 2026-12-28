module

public import Directions.Occupancy.Basic

/-!
# Line segments and proper crossings for the incidence bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace ST

/-- The point (u,v) also represents the nonvertical line y = ux - v. -/
def val (l : ℂ) (x : ℝ) : ℝ := l.re*x - l.im

def Hit (l p : ℂ) : Prop := val l p.re = p.im

instance (l p : ℂ) : Decidable (Hit l p) := inferInstanceAs (Decidable (val l p.re = p.im))

variable {P L : Finset ℂ} {p q l j : ℂ}

theorem hit_comm : Hit l p ↔ Hit p l := by
  unfold Hit val
  constructor <;> intro h <;> linarith

theorem slope_ext (ha : Hit l p) (hb : Hit j p) (ht : l.re = j.re) : l = j := by
  refine Complex.ext ht ?_
  unfold Hit val at ha hb
  rw [ht] at ha
  linarith

theorem rise (ha : Hit l p) (hb : Hit j p) (ht : l.re < j.re)
    {x : ℝ} (hx : p.re < x) : val l x < val j x := by
  unfold Hit val at *
  nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hx)]

theorem hit_ext (ha : Hit l p) (hb : Hit l q) (ht : p.re = q.re) : p = q :=
  Complex.ext ht (by unfold Hit at ha hb; rw [← ha, ← hb, ht])

@[ext] structure Seg where
  l : ℂ
  a : ℂ
  b : ℂ
  deriving DecidableEq

variable {e f g : Seg}

/-- A segment joins two consecutive incidences on its supporting line. -/
structure Proper (P : Finset ℂ) (e : Seg) : Prop where
  left : e.a ∈ P
  right : e.b ∈ P
  start : Hit e.l e.a
  stop : Hit e.l e.b
  lt : e.a.re < e.b.re
  none : ∀ p ∈ P, Hit e.l p → e.a.re < p.re → e.b.re ≤ p.re

def Across (e f : Seg) : Prop :=
  e.l.re ≠ f.l.re ∧ ∃ x : ℝ, val e.l x = val f.l x ∧
    e.a.re < x ∧ x < e.b.re ∧ f.a.re < x ∧ x < f.b.re

theorem Across.symm (h : Across e f) : Across f e := by
  obtain ⟨hn,x,hx,a,b,c,d⟩ := h
  exact ⟨hn.symm,x,hx.symm,c,d,a,b⟩

theorem across_of_reverse {x y : ℝ} (a : e.a.re ≤ x) (b : y ≤ e.b.re)
    (c : f.a.re ≤ x) (d : y ≤ f.b.re) (h : x < y)
    (hx : val e.l x < val f.l x) (hy : val f.l y < val e.l y) : Across e f := by
  unfold val at hx hy
  have hp : 0 < e.l.re-f.l.re := pos_of_mul_pos_left
    (show 0 < (e.l.re-f.l.re)*(y-x) by nlinarith) (sub_nonneg.mpr h.le)
  let r := (e.l.im-f.l.im)/(e.l.re-f.l.re)
  have h₁ : x < r := (lt_div_iff₀ hp).mpr (by nlinarith)
  have h₂ : r < y := (div_lt_iff₀ hp).mpr (by nlinarith)
  refine ⟨sub_ne_zero.mp hp.ne',r,?_,a.trans_lt h₁,h₂.trans_le b,c.trans_lt h₁,h₂.trans_le d⟩
  have hh := div_mul_cancel₀ (e.l.im-f.l.im) hp.ne'
  unfold val r
  linarith

theorem Proper.same (he : Proper P e) (hf : Proper P f) (hl : e.l = f.l) {x : ℝ}
    (ha : e.a.re < x) (hb : x < e.b.re) (hc : f.a.re < x) (hd : x < f.b.re) :
    e = f := by
  have ha' := he.start
  have hb' := he.stop
  rw [hl] at ha' hb'
  have heq : e.a.re = f.a.re := by
    rcases lt_trichotomy e.a.re f.a.re with h|h|h
    · exact False.elim ((he.none _ hf.left (hl.symm ▸ hf.start) h).not_gt (hc.trans hb))
    · exact h
    exact False.elim ((hf.none _ he.left ha' h).not_gt (ha.trans hd))
  have hbq : e.b.re = f.b.re := le_antisymm
    (he.none _ hf.right (hl.symm ▸ hf.stop) (ha.trans hd))
    (hf.none _ he.right hb' (hc.trans hb))
  exact Seg.ext hl (hit_ext ha' hf.start heq) (hit_ext hb' hf.stop hbq)

theorem Proper.unique (he : Proper P e) (hf : Proper P f) (ha : e.a = f.a)
    (hl : e.l.re = f.l.re) : e = f := by
  have heq := slope_ext he.start (ha.symm ▸ hf.start) hl
  have h : e.a.re < min e.b.re f.b.re := lt_min he.lt (ha.symm ▸ hf.lt)
  obtain ⟨x,h₁,h₂⟩ := exists_between h
  exact he.same hf heq h₁ (lt_min_iff.mp h₂).1 (ha ▸ h₁) (lt_min_iff.mp h₂).2

theorem Across.four (h : Across e f) (he : Proper P e) (hf : Proper P f) :
    e.a ≠ f.a ∧ e.a ≠ f.b ∧ e.b ≠ f.a ∧ e.b ≠ f.b := by
  obtain ⟨hn,x,hx,h₁,h₂,h₃,h₄⟩ := h
  have t : ∀ u, Hit e.l u → Hit f.l u → u.re = x := by
    intro u a b
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    unfold Hit val at a b
    unfold val at hx
    linarith
  exact ⟨fun z => h₁.ne (t _ he.start (z.symm ▸ hf.start)),
    fun z => h₁.ne (t _ he.start (z.symm ▸ hf.stop)),
    fun z => h₂.ne' (t _ he.stop (z.symm ▸ hf.start)),
    fun z => h₂.ne' (t _ he.stop (z.symm ▸ hf.stop))⟩

end ST

end Directions
