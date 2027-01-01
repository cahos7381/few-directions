/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.MiniCertRecognize

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes.RatWindow.Mini

/-! Terminal tests in the seven fixed-parameter searches. -/

variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {f : ℕ → V} {m i j : ℕ}

def circle (f : ℕ → V) (m : ℕ) := (f 0 :: fixed f 0 m) ++ [f (m-1) - f 0]

theorem circle_hit (H : C.SingleMini l w) (h : Fits w f C.s)
    (hi : i < j) (hj : j < C.s) :
    ∃ u ∈ circle f C.s, (f i-f j).cross u = 0 := by
  obtain ⟨v,hv,he⟩ := H.close i j hi hj
  have hm := H.low
  have hp := (h i (by omega)).sub (h j hj)
  rcases List.mem_append.mp hv with hx|hx
  · rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨_,List.mem_append_left _ List.mem_cons_self,hp.cross_zero (h 0 (by omega)) he⟩
    obtain ⟨u,hu,ha⟩ := h.fixed hx
    exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ hu),hp.cross_zero ha he⟩
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),
    hp.cross_zero ((h _ (by omega)).sub (h _ (by omega))) he⟩

def extended (f : ℕ → V) (m i : ℕ) : V :=
  if i < m then f i else ⟨-(f (i-m)).x,-(f (i-m)).y,(f (i-m)).d⟩

theorem extended_at (H : C.SingleMini l w) (h : Fits w f C.s) (hi : i < 2*C.s) :
    (extended f C.s i).At (w i) := by
  unfold extended
  split
  · exact h _ (by omega)
  have hh := h (i-C.s) (by omega)
  have he : w i = -w (i-C.s) := by
    simpa only [Nat.sub_add_cancel (show C.s ≤ i by omega)] using H.negative (i-C.s)
  rw [he]
  constructor
  · exact hh.nd
  · simp [hh.real]
  simp [hh.imag]

def straight (p q r : V) := (q-p).cross (r-p) == 0

theorem straight_sound {p q r : V} {x y z : ℂ} (hp : p.At x) (hq : q.At y) (hr : r.At z)
    (h : straight p q r = true) : Directions.turn x y z = 0 := by
  have hh := (hq.sub hp).cross_cast (hr.sub hp)
  rw [show (q-p).cross (r-p) = 0 from beq_iff_eq.mp h,Int.cast_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero (hq.sub hp).nd (hr.sub hp).nd)

inductive Test where
  | diff (i j : ℕ)
  | line (i : ℕ)
  | row
  | model (i : ℕ)

def pass (f : ℕ → V) (m : ℕ) : Test → Bool
  | .diff i j =>
      decide (i < j ∧ j < m) && (circle f m).all fun p => (f i-f j).cross p != 0
  | .line i =>
      let a := extended f m
      decide (i+3 < 2*m) && straight (a i) (a (i+1)) (a (i+2)) &&
        straight (a (i+1)) (a (i+2)) (a (i+3))
  | .row =>
      decide (m=4) && (f 2).matchesAt ⟨-1,1,2⟩ && (f 3).matchesAt ⟨-2,1,1⟩
  | .model i => recognize m f i

theorem pass_sound {a : Test} (H : C.SingleMini l w) (h : Fits w f C.s)
    (hc : pass f C.s a = true) : Atlas.Listed Atlas.singles (miniShape C.s w) := by
  have hs := H.low
  cases a with
  | diff i j =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at hc
    obtain ⟨⟨hi,hj⟩,hn⟩ := hc
    obtain ⟨u,hu,he⟩ := circle_hit H h hi hj
    exact False.elim (hn u hu he)
  | line i =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hi,ha⟩,hb⟩ := hc
    have hh (j) (hj : j ≤ i+3) := extended_at H h (i:=j) (by omega)
    exact False.elim (H.no_four_all i
      ⟨straight_sound (hh _ (by omega)) (hh _ (by omega)) (hh _ (by omega)) ha,
       straight_sound (hh _ (by omega)) (hh _ (by omega)) (hh _ (by omega)) hb⟩)
  | row =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hm,ha⟩,hb⟩ := hc
    apply False.elim
    apply H.nonrow
    rw [hm]
    apply small_row w H.first H.second
    · rw [←((h 2 (by omega)).transfer ha).eval_eq]
      norm_num [V.eval]
    rw [←((h 3 (by omega)).transfer hb).eval_eq]
    norm_num [V.eval]
  | model i => exact recognize_sound h hc

end IndexedSpokes.RatWindow.Mini

end Directions.Critical
