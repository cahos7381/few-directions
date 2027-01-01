/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Oblique.GridObliqueProfile
public import Grid31.Grid.GridShape

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Extract the two oriented coordinates of a near-maximal oblique parabola. -/

namespace Oblique

/-- Both offsets are in the first placement. Reflections are independent.
The equation is symmetric in the oriented coordinates. -/
structure Copy (N : ℕ) where
  rx : Bool
  ry : Bool
  x0 : ℤ
  y0 : ℤ
  firstX : Placement N 0 x0
  firstY : Placement N 0 y0

variable {N : ℕ} {S : Points} {F : Form ℤ}

namespace Copy

variable (p : Copy N)

def x (j : ℤ × ℤ) := flip N p.rx j.1-p.x0
def y (j : ℤ × ℤ) := flip N p.ry j.2-p.y0

def Fits (j : ℤ × ℤ) : Prop := (p.x j-p.y j)^2-3*(p.x j+p.y j)+2 = 0

def standard (N : ℕ) : Copy N :=
  ⟨false,false,0,0,Placement.zero _,Placement.zero _⟩

end Copy

theorem relation {x y a b : ℤ} (hx : 6*x = height a) (hy : 6*y = height b)
    (ha : a-b = 3) : x-y = b+1 ∧ (x-y)^2-3*(x+y)+2 = 0 := by
  unfold height at hx hy
  have he : a = b+3 := by omega
  rw [he] at hx
  have hh : x-y = b+1 := by nlinarith only [hx,hy]
  refine ⟨hh,?_⟩
  rw [hh]
  nlinarith only [hh,hy]

theorem fits {x y a b : ℤ} (hx : 6*x = height a) (hy : 6*y = height b)
    (ha : b-a = 3 ∨ a-b = 3) : (x-y)^2-3*(x+y)+2 = 0 := by
  rcases ha with h|h
  · linear_combination (relation hy hx h).2
  exact (relation hx hy h).2

theorem parabola (hd : F.delta = 0) (hf : F.disc ≠ 0) (hb : F.b ≠ 0)
    (hp : F.primitive) (hB : F.bounded (N^16)) (hn : 10000 ≤ N)
    (hl : FewLabels N) (hS : Inside N S) (he : Lies F S) (hs : 2*count N ≤ S.card+2) :
    S.card+2 = 2*count N ∧ ∃ p : Copy N, ∀ j ∈ S, p.Fits j := by
  have hw : Large N S.card := lt_of_lt_of_le (near_large hn)
    (Nat.pow_le_pow_left (show 2*count N-2 ≤ S.card by omega) 2)
  have hpos := count_near hn
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨f⟩ := Form.frame hd hf
  have hv : f.v ≠ 0 := fun h => hb (by rw [f.bb,h,mul_zero])
  have hu : f.u ≠ 0 := fun h => hb (by simp [f.bb,h])
  obtain ⟨a⟩ := f.scale hp (he o ho)
  have c := a.chart (by omega : 2 ≤ N) hB he ho
  obtain ⟨p⟩ := a.x_profile he hS c hv hl hw
  obtain ⟨q⟩ := a.y_profile he hS c hu hl hw
  obtain ⟨hm,_,ht⟩ := (a.x_window he hS).rigid c (mul_ne_zero hv f.nz) hl hw
  rw [hm] at ht
  obtain ⟨j,hj,_,hj'⟩ := empty_code ht
  obtain ⟨hs',hc,hx,hy⟩ := aligned p q c.inj (fun _ _ => Prod.ext) hn hs c.zero ⟨j,hj,hj'⟩
  refine ⟨hc,⟨p.rev,q.rev,p.offset,q.offset,hx,hy⟩,?_⟩
  intro i hi
  exact fits (p.eqn i hi) (q.eqn i hi) (by omega)

end Oblique

end Directions.Grid
