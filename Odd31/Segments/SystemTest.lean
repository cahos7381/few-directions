/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemContact
public import Odd31.Segments.SystemSign

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Signed tests on a list of exact coordinates in a common real quadratic field. -/

namespace System

open Atlas

variable {P Q : Finset ℂ} {x y z : ℂ} {d : ℕ} {p q u v : V} {S : List V}

abbrev Stroke := V × V

variable {e f : Stroke} {R : List Stroke}

def eval (d : ℕ) (e : Stroke) : Edge := (e.1.eval d,e.2.eval d)

def vec (e : Stroke) := e.2.sub e.1

def turn90 (p : V) : V := ⟨-p.ya,-p.yb,p.xa,p.xb,p.den⟩

theorem turn90_eval (d : ℕ) (p : V) : (turn90 p).eval d = perp (p.eval d) := by
  apply Complex.ext <;> simp [turn90,perp,V.eval]
  ring

def Inside (e : Stroke) (S : List V) : Prop := e.1 ∈ S ∧ e.2 ∈ S

def Good (e : Stroke) : Prop := e.1.good = true ∧ e.2.good = true

theorem Inside.good (he : Inside e S) (h : S.all V.good = true) : Good e :=
  ⟨List.all_eq_true.mp h _ he.1,List.all_eq_true.mp h _ he.2⟩

theorem Good.vec_eval (h : Good e) (d : ℕ) :
    (vec e).eval d = (eval d e).2 - (eval d e).1 :=
  V.sub_eval d h.2 h.1

theorem Good.ne (h : Good e) (hv : (vec e).live d = true) :
    (eval d e).1 ≠ (eval d e).2 := by
  have hn := V.live_sound hv
  rw [h.vec_eval] at hn
  exact (sub_ne_zero.mp hn).symm

def board (d : ℕ) (S : List V) := (S.map (V.eval d)).toFinset

theorem mem_board (h : p ∈ S) : p.eval d ∈ board d S :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)

def betweenTest (d : ℕ) (e : Stroke) (p : V) : Bool :=
  e.1.sturn d e.2 p == 0 && (p.sub e.1).sdet d (turn90 (p.sub e.2)) == -1

theorem betweenTest_iff (he : Good e) (hp : p.good = true)
    (hn : (eval d e).1 ≠ (eval d e).2) :
    betweenTest d e p = true ↔ p.eval d ∈ openSegment ℝ (eval d e).1 (eval d e).2 := by
  simp only [betweenTest,Bool.and_eq_true,beq_iff_eq,V.sturn_eq d he.1 he.2 hp,
    V.sdet_eq,turn90_eval,V.sub_eval d hp he.1,V.sub_eval d hp he.2,signReal_zero,
    signReal_neg,between hn]
  rfl

def clear (d : ℕ) (S : List V) (e : Stroke) : Bool := S.all fun p => !betweenTest d e p

theorem clear_iff (he : Inside e S) (hs : S.all V.good = true)
    (hn : (eval d e).1 ≠ (eval d e).2) :
    clear d S e = true ↔ Primitive (board d S) (eval d e) := by
  constructor
  · intro h
    refine ⟨mem_board he.1,mem_board he.2,hn,?_⟩
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have hu := List.all_eq_true.mp h p hp
    simpa only [Bool.not_eq_true',←Bool.not_eq_true,betweenTest_iff (he.good hs)
      (List.all_eq_true.mp hs p hp) hn] using hu
  intro h
  refine List.all_eq_true.mpr fun p hp => ?_
  have hu := h.2.2.2 _ (mem_board hp)
  simpa only [Bool.not_eq_true',←Bool.not_eq_true,betweenTest_iff (he.good hs)
    (List.all_eq_true.mp hs p hp) hn] using hu

def contact (d : ℕ) (e f : Stroke) : Bool :=
  decide (e.1.sturn d e.2 f.1 * e.1.sturn d e.2 f.2 ≤ 0)

private theorem sign_nonpos {a b : ℝ} :
    signReal a * signReal b ≤ 0 ↔ a*b ≤ 0 := by
  rw [mul_nonpos_iff,mul_nonpos_iff]
  have p (x : ℝ) : 0 ≤ signReal x ↔ 0 ≤ x := by
    unfold signReal
    split_ifs <;> norm_num <;> linarith
  have q (x : ℝ) : signReal x ≤ 0 ↔ x ≤ 0 := by
    unfold signReal
    split_ifs <;> norm_num <;> linarith
  simp only [p,q]

theorem contact_iff (he : Good e) (hf : Good f) :
    contact d e f = true ↔ Meets (eval d e) (eval d f) := by
  rw [contact,decide_eq_true_eq,V.sturn_eq d he.1 he.2 hf.1,
    V.sturn_eq d he.1 he.2 hf.2,sign_nonpos,meets_iff]
  rfl

def compat (d : ℕ) (e f : Stroke) := contact d e f || contact d f e

theorem compat_iff (he : Good e) (hf : Good f) :
    compat d e f = true ↔ Compatible (eval d e) (eval d f) := by
  rw [compat,Bool.or_eq_true,contact_iff he hf,contact_iff hf he,Compatible]

end System


end Directions.Critical
