/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.MiniCertNext

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Cert.Single.Mini

open IndexedSpokes

/-! A completed half-turn also tests differences falling in the closing gap. -/

variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ} {f : ℕ → V} {m : ℕ}
  {b : Mode} {e : List ℤ} {P : Prefix} {gold : Bool}

def circle (f : ℕ → V) (m : ℕ) := (f 0 :: fixed f 0 m) ++ [f (m-1) - f 0]

theorem circle_hit (H : C.SingleMini l w) (h : Fits w t f C.s)
    {i j : ℕ} (hi : i < j) (hj : j < C.s) :
    ∃ u ∈ circle f C.s, (V.cross (f i-f j) u).At t 0 := by
  obtain ⟨v,hv,he⟩ := H.close i j hi hj
  have hm := H.low
  have hp := (h i (by omega)).sub (h j hj)
  rcases List.mem_append.mp hv with hx|hx
  · rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨_,List.mem_append_left _ List.mem_cons_self,hp.detEq (h 0 (by omega)) he⟩
    obtain ⟨u,hu,ha⟩ := fixed_complete h hx
    exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ hu),hp.detEq ha he⟩
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),
    hp.detEq ((h _ (by omega)).sub (h _ (by omega))) he⟩

def goldPoly : Poly := Poly.X * Poly.X - Poly.X - 1

def closedData (f : ℕ → V) (m : ℕ) (exc : List ℤ) (gold : Bool) : Problem :=
  let p := data f (m-1) exc
  { p with
    neq := p.neq ++ if gold then [goldPoly] else []
    any := p.any ++ (List.range m).flatMap fun i =>
      (List.range' (i+1) (m-(i+1))).map fun j =>
        (circle f m).map fun u => V.cross (f i-f j) u }

theorem closed_holds (H : Scenario b e C l w t) (h : Fits w t f C.s)
    (hg : gold = true → t*t-t-1 ≠ 0) :
    (closedData f C.s (b.exc ++ e) gold).Holds t := by
  have hm := H.window.low
  have h' : Fits w t f (C.s-1+1) := by rwa [show C.s-1+1=C.s by omega]
  have hd := data_holds H.window h' (by omega) H.exc
  refine ⟨hd.pos,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact hd.neq _ ha
    cases gold with
    | false => simp at ha
    | true =>
      obtain rfl := List.mem_singleton.mp (show a ∈ [goldPoly] from ha)
      exact ⟨_,(((Poly.atX t).mul (Poly.atX t)).sub (Poly.atX t)).sub (Poly.at1 t),hg rfl⟩
  intro L hL
  rcases List.mem_append.mp hL with ha|ha
  · exact hd.any _ ha
  obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range'.mp hj
  obtain ⟨u,hu,he⟩ := circle_hit H.window h (i:=i) (j:=j) (by omega) (by omega)
  exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,he⟩

def ruledOut (b : Mode) (e : List ℤ) (P : Prefix) (gold : Bool) (c : Refutation) :=
  (closedData (atIndex P) P.length (b.exc ++ e) gold).check c

theorem ruled_out {c : Refutation} (hc : ruledOut b e P gold c = true)
    (H : Scenario b e C l w t) (h : Fits w t (atIndex P) P.length) (hm : C.s = P.length)
    (hg : gold = true → t*t-t-1 ≠ 0) : False := by
  have hd := closed_holds H (show Fits w t (atIndex P) C.s by rwa [hm]) hg
  rw [hm] at hd
  exact Problem.refute hd H.pos c hc

theorem by_refutation (b : Mode) (e : List ℤ) (P : Prefix) (c : Refutation)
    (hc : ruledOut b e P false c = true) : Closed b e P := by
  intro C l w t H h hm
  exact False.elim (ruled_out hc H h hm (by simp))

def seam (f : ℕ → V) (m : ℕ) : Bool :=
  (V.area (f (m-3)) (f (m-2)) (f (m-1))).vanishes &&
  (V.area (f (m-2)) (f (m-1)) (-(f 0))).vanishes

theorem by_seam (b : Mode) (e : List ℤ) (P : Prefix)
    (hc : seam (atIndex P) P.length = true) : Closed b e P := by
  intro C l w t H h hm
  have H' := H.window
  have hl := H'.low
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
  have h1 := (h (P.length-3) (by omega)).zeroArea (h _ (by omega)) (h _ (by omega)) ha
  have h2 := (h (P.length-2) (by omega)).zeroArea (h _ (by omega)) (h 0 (by omega)).neg hb
  apply False.elim
  apply H'.no_four_all (P.length-3)
  rw [show P.length-3+1=P.length-2 by omega,show P.length-3+2=P.length-1 by omega,
    show P.length-3+3=0+C.s by omega,H'.negative]
  exact ⟨h1,h2⟩

end Cert.Single.Mini

end Directions.Critical
