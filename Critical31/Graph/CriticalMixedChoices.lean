/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedLines

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Intersections for a new ray and for extending the current ray. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

def intersections (m : List ℕ) (f : ℕ → ℕ → V) (j i a : ℕ) : List V :=
  (firstLines m f j).flatMap fun u =>
    (choices m f j 0 i a).map fun v => V.hit (f (j-2) 0) (f i a) u v

def radialHits (m : List ℕ) (f : ℕ → ℕ → V) (j b : ℕ) : List V :=
  (choices m f j b (j-2) 0).map fun u => V.hit (f (j-2) 0) ⟨0,0,1⟩ u (f j 0)

theorem line_sums_independent (hx : det (x+z) u = 0) (hy : det (y+z) v = 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hd : det (x+z) (y+z) ≠ 0) : det u v ≠ 0 := by
  intro h
  have h₁ := IndexedSpokes.det_line_zero hv (x:=u) (y:=y+z)
    (by rw [det_swap,h,neg_zero]) (by rw [det_swap,hy,neg_zero])
  exact hd (IndexedSpokes.det_line_zero hu (by rw [det_swap,hx,neg_zero]) h₁)

theorem same_spoke_independent (hx : 0 < det x z) (hy : det x y = 0) (hn : x ≠ y) :
    det (x+z) (y+z) ≠ 0 := by
  intro h
  have h₁ : det (x-y) x = 0 := by
    rw [det_sub_left,det_self,det_swap x y,hy,neg_zero,sub_zero]
  have h₂ : det (x-y) z = 0 := by
    rw [det_sub_left]
    rw [det_add_left,det_add_right,det_add_right,det_self,hy,det_swap y z] at h
    linarith
  exact hx.ne' (IndexedSpokes.det_line_zero (sub_ne_zero.mpr hn) h₁ h₂)

theorem triple_independent (hx : 0 < det x z) (hn : Directions.turn x y u ≠ 0) :
    det (x+z) (y+z) ≠ 0 ∨ det (x+z) (u+z) ≠ 0 := by
  by_contra! hh
  exact hn (IndexedSpokes.det_line_zero (sum_ne hx) (det_shift hh.1) (det_shift hh.2))

theorem V_zero : V.At ⟨0,0,1⟩ 0 := by constructor <;> simp

variable (H : MixedFacts m w full) (F : Apart m w f j b)
include H F

theorem intersection_complete (hl : 2 ≤ j) (hj : j < m.length) (hb : b=0)
    (hi : i+1 < j) (ha : a < n m i)
    (hd : det (w (j-2) 0+w j 0) (w i a+w j 0) ≠ 0) :
    ∃ p ∈ intersections m f j i a, p.At (w j b) := by
  subst b
  obtain ⟨p,hp,u,hu,hn,hx⟩ := first_complete H F hl hj
  obtain ⟨q,hq,v,hv,hn',hy⟩ := choices_complete H F hi ha hj (H.pos j hj)
  have hh := line_sums_independent hx hy hn hn' hd
  have hf := (F (j-2) 0 (by omega) (H.pos _ (by omega)) (by omega)).hit
    (F i a (by omega) ha (by omega)) hu hv hh
  rw [←IndexedSpokes.line_intersection hx hy hh] at hf
  exact ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,hf⟩

theorem radial_complete (hl : 2 ≤ j) (hj : j < m.length) (hb : b < n m j) (hp : 0 < b) :
    ∃ p ∈ radialHits m f j b, p.At (w j b) := by
  have hq := H.pos (j-2) (by omega)
  obtain ⟨p,hp',u,hu,hn,hx⟩ := choices_complete H F (by omega) hq hj hb
  have hy : det (0+w j b) (w j 0) = 0 := by
    rw [zero_add];exact H.along _ _ _ hj hb (H.pos _ hj)
  have hh : det u (w j 0) ≠ 0 := by
    intro h
    have h₁ := IndexedSpokes.det_line_zero hn (x:=w (j-2) 0+w j b) (y:=w j 0)
      (by rw [det_swap,hx,neg_zero]) h
    rw [det_add_left,←show 0+w j b=w j b from zero_add _,hy,add_zero] at h₁
    exact (H.order _ _ _ _ (by omega) hj hq (H.pos _ hj)).ne' h₁
  have hf := (F _ _ (by omega) hq (by omega)).hit V_zero hu (F _ _ hj (H.pos _ hj)
    (by omega)) hh
  rw [←IndexedSpokes.line_intersection hx hy hh] at hf
  exact ⟨_,List.mem_map.mpr ⟨p,hp',rfl⟩,hf⟩

end MixCert

end Directions.Critical
