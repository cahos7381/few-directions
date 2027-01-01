/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedPrefix

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Exact changes of basis for an arithmetic state transition. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

def reframe (x y z : V) : V :=
  ⟨z.cross y*x.d,x.cross z*y.d,x.cross y*z.d⟩

theorem reframe_sound {r : V} (hp : p.At x) (hq : q.At y) (hr : r.At z)
    (h : det x y ≠ 0) : (reframe p q r).At (IndexedSpokes.frame x y z) := by
  constructor
  · simp only [reframe,Int.cast_mul,hp.cross_cast hq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp.nd hq.nd) h) hr.nd
  · simp only [reframe,IndexedSpokes.frame,Int.cast_mul,hp.cross_cast hq,hr.cross_cast hq]
    field_simp
  simp only [reframe,IndexedSpokes.frame,Int.cast_mul,hp.cross_cast hq,hp.cross_cast hr]
  field_simp

theorem ordered_sound (hp : p.At x) (hq : q.At y) (h : p.ordered q = true) :
    0 < det x y := by
  rw [V.ordered,decide_eq_true_eq,←Int.cast_pos (R:=ℝ),Int.cast_mul,Int.cast_mul,
    hp.cross_cast hq] at h
  apply pos_of_mul_pos_left _ (sq_nonneg ((p.d:ℝ)*q.d))
  linarith only [h]

theorem at_eval (hp : p.d ≠ 0) : p.At p.eval := by
  have hh : (p.d:ℝ) ≠ 0 := by exact_mod_cast hp
  exact ⟨hh,(mul_div_cancel₀ _ hh).symm,(mul_div_cancel₀ _ hh).symm⟩

def encodes (m : List ℕ) (g f : ℕ → ℕ → V) : Bool :=
  (List.range m.length).all fun i =>
    (List.range (n m i)).all fun a => (g i a).matchesAt (f i a)

theorem encodes_sound {g : ℕ → ℕ → V} (hg : Fits m w g) (he : encodes m g f = true) :
    Fits m w f := by
  simp only [encodes,List.all_eq_true,List.mem_range] at he
  exact fun i a hi ha => (hg i a hi ha).transfer (he i hi a ha)

def reframed (f : ℕ → ℕ → V) (k i a : ℕ) := reframe (f k 0) (f (k+1) 0) (f (k+i) a)

theorem shift_frame (H : MixedFacts m w full) (F : Fits m w f)
    (hk : k+1 < m.length) (hp : p.At z) :
    (reframe (f k 0) (f (k+1) 0) p).At (IndexedSpokes.frame (w k 0) (w (k+1) 0) z) :=
  reframe_sound (F _ _ (by omega) (H.pos _ (by omega))) (F _ _ hk (H.pos _ hk)) hp
    (H.order _ _ _ _ (by omega) hk (H.pos _ (by omega)) (H.pos _ hk)).ne'

theorem shift_fits (H : MixedFacts m w full) (F : Fits m w f) (hk : k+1 < m.length) :
    Fits (m.drop k) (mixedShift w k) (reframed f k) := by
  intro i a hi ha
  rw [List.length_drop] at hi
  rw [n,List.getElem?_drop] at ha
  exact shift_frame H F hk (F (k+i) a (by omega) ha)

end MixCert

end Directions.Critical
