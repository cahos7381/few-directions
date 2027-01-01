/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedStart

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Extending the retained initial spoke to its first four points. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

def axisBase (p : V) : V := ⟨-p.x,0,p.d⟩
def axisNext (p q : V) : V := ⟨p.y*q.x-p.x*q.d,0,p.d*q.d⟩
def axisFixed (p : V) : V := ⟨-p.x,0,p.d-p.y⟩

def larger (p q : V) : Bool := decide (0 < (p-q).x * (p-q).d)

def radii (f : ℕ → ℕ → V) (b : ℕ) : List V :=
  let p := f 2 0
  (axisBase p :: axisFixed p :: (List.range b).map (fun c => axisNext p (f 0 c))).filter
    (fun q => larger q (f 0 (b-1)))

def pairs (f : ℕ → ℕ → V) : List (V × V) :=
  (radii f 2).flatMap (fun p => (radii (push f 0 2 p) 3).map (fun q => (p,q)))

def fill (f : ℕ → ℕ → V) (e : V × V) := push (push f 0 2 e.1) 0 3 e.2

theorem axisBase_sound (hp : p.At z) (hx : x.re = -z.re) (hi : x.im=0) :
    (axisBase p).At x := by
  constructor
  · exact hp.nd
  · simp only [axisBase,Int.cast_neg,hp.real,hx,mul_neg]
  simp [axisBase,hi]

theorem axisNext_sound (hp : p.At z) (hq : q.At y) (hx : x.re = -z.re+z.im*y.re) (hi : x.im=0) :
    (axisNext p q).At x := by
  constructor
  · simp only [axisNext,Int.cast_mul]
    exact mul_ne_zero hp.nd hq.nd
  · simp only [axisNext,Int.cast_mul,Int.cast_sub,hp.real,hp.imag,hq.real,hx]
    ring
  simp [axisNext,hi]

theorem axisFixed_sound (hp : p.At z) (he : z.im≠1) (hx : x.re = -z.re/(1-z.im)) (hi : x.im=0) :
    (axisFixed p).At x := by
  have hh := sub_ne_zero.mpr (Ne.symm he)
  constructor
  · simp only [axisFixed,Int.cast_sub,hp.imag,←mul_one_sub]
    exact mul_ne_zero hp.nd hh
  · simp only [axisFixed,Int.cast_neg,Int.cast_sub,hp.real,hp.imag,hx]
    field_simp
  simp [axisFixed,hi]

theorem larger_complete (hp : p.At x) (hq : q.At y) (he : y.re < x.re) :
    larger p q = true := by
  rw [larger,decide_eq_true_eq,←Int.cast_pos (R:=ℝ),Int.cast_mul,(hp.sub hq).real,
    Complex.sub_re,mul_right_comm]
  exact mul_pos ((sq ((p-q).d:ℝ)) ▸ sq_pos_of_ne_zero (hp.sub hq).nd) (sub_pos.mpr he)

theorem radii_complete (H : MixedFacts [4,1,1] w false) (hz : (f 2 0).At (w 2 0))
    (hb : 2 ≤ b) (hb' : b < 4) (hf : ∀ a, a < b → (f 0 a).At (w 0 a)) :
    ∃ p ∈ radii f b, p.At (w 0 b) := by
  have hi := H.horizontal b hb'
  have h₀ (p : V) (hp : p.At (w 0 b)) : larger p (f 0 (b-1)) = true :=
    larger_complete hp (hf _ (by omega)) (H.radii _ _ (by omega) hb')
  rcases H.long_init (by decide) rfl b hb hb' with h|⟨a,ha,h⟩|⟨hne,h⟩
  · have hp := axisBase_sound hz h hi
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_cons_self,h₀ _ hp⟩,hp⟩
  · have hp := axisNext_sound hz (hf _ ha) h hi
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩)),h₀ _ hp⟩,hp⟩
  have hp := axisFixed_sound hz hne h hi
  exact ⟨_,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self,h₀ _ hp⟩,hp⟩

theorem pairs_complete (H : MixedFacts [4,1,1] w false) (F : Fits [2,1,1] w f) :
    ∃ e ∈ pairs f, e.1.At (w 0 2) ∧ e.2.At (w 0 3) := by
  have hz := F 2 0 (by decide) (by decide)
  obtain ⟨p,hp,hx⟩ := radii_complete H hz le_rfl (by decide) (fun a h => F 0 a (by decide) h)
  have hz' : (push f 0 2 p 2 0).At (w 2 0) := hz
  obtain ⟨q,hq,hy⟩ := radii_complete H hz' (b:=3) (by decide) (by decide) (by
    intro a ha
    rcases lt_or_eq_of_le (show a≤2 by omega) with h|rfl
    · simp only [push,h.ne,and_false,ite_false]
      exact F _ _ (by decide) h
    exact hx)
  exact ⟨(p,q),List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,hx,hy⟩

theorem filled {e : V × V} (F : Fits [2,1,1] w f)
    (hp : e.1.At (w 0 2)) (hq : e.2.At (w 0 3)) : Fits [4,1,1] w (fill f e) := by
  intro i a hi ha
  have hh : i<3 := hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · have hl : a<4 := ha
    rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl|rfl
    · exact F 0 0 (by decide) (by decide)
    · exact F 0 1 (by decide) (by decide)
    · exact hp
    exact hq
  · exact F 1 a (by decide) ha
  exact F 2 a (by decide) ha

end MixCert

end Directions.Critical
