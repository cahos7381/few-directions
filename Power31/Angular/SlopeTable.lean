/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.Quantile
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- A rectangular table of slopes, indexed in nondecreasing order with
arbitrary ordering of equal entries. Both horizontal and vertical
coordinates can be renormalized. -/
structure Table where
  X : Finset ℂ
  Y : Finset ℂ
  x : ℕ → ℂ
  y : ℕ → ℂ
  v : ℂ → ℝ
  p : ℂ → ℝ
  f : ℕ → ℝ
  left : ∀ i, x i ∈ X
  right : ∀ i, y i ∈ Y
  bij : Set.BijOn (fun i => (x i,y i)) ↑(range (X.card*Y.card)) ↑(X ×ˢ Y)
  mono : Monotone f
  normX : ∀ a ∈ X, 0 ≤ v a ∧ v a < 1
  normY : ∀ b ∈ Y, 0 ≤ v b ∧ v b < 1
  wide : ∀ a ∈ X, ∀ b ∈ Y, 1/8 ≤ v b - v a
  slope : ∀ i, (v (y i) - v (x i)) * f i = p (y i) - p (x i)

namespace Table
variable (T : Table) {u u' v v' : ℂ} {i j a n : ℕ}

def M := T.X.card * T.Y.card

def edge (i : ℕ) := (T.x i, T.y i)

theorem edge_in (i : ℕ) : T.edge i ∈ T.X ×ˢ T.Y := mem_product.mpr ⟨T.left i,T.right i⟩

theorem posX : 0 < T.X.card := card_pos.mpr ⟨_,T.left 0⟩

theorem posY : 0 < T.Y.card := card_pos.mpr ⟨_,T.right 0⟩

theorem pos : 0 < T.M := Nat.mul_pos T.posX T.posY

theorem injective : Set.InjOn T.edge ↑(range T.M) := T.bij.injOn

theorem unique (hi : i ∈ range T.M) (hj : j ∈ range T.M)
    (hx : T.x i = T.x j) (hy : T.y i = T.y j) : i = j :=
  T.injective hi hj (Prod.ext hx hy)

theorem exists_rank (hu : u ∈ T.X) (hv : v ∈ T.Y) :
    ∃ i ∈ range T.M, T.x i = u ∧ T.y i = v := by
  obtain ⟨i,hi,he⟩ := T.bij.surjOn (show (u,v) ∈ T.X ×ˢ T.Y from mem_product.mpr ⟨hu,hv⟩)
  exact ⟨i,hi,congrArg Prod.fst he,congrArg Prod.snd he⟩

def idx (u v : ℂ) := if h : u ∈ T.X ∧ v ∈ T.Y then (T.exists_rank h.1 h.2).choose else 0

theorem spec (hu : u ∈ T.X) (hv : v ∈ T.Y) :
    T.idx u v ∈ range T.M ∧ T.x (T.idx u v) = u ∧ T.y (T.idx u v) = v := by
  rw [idx,dite_eq_left ⟨hu,hv⟩]
  exact (T.exists_rank hu hv).choose_spec

theorem at_idx (hi : i ∈ range T.M) : T.idx (T.x i) (T.y i) = i := by
  obtain ⟨h₁,h₂,h₃⟩ := T.spec (T.left i) (T.right i)
  exact T.unique h₁ hi h₂ h₃

theorem formula (hu : u ∈ T.X) (hv : v ∈ T.Y) :
    (T.v v - T.v u) * T.f (T.idx u v) = T.p v - T.p u := by
  have h := T.slope (T.idx u v)
  rwa [(T.spec hu hv).2.1,(T.spec hu hv).2.2] at h

theorem width (hu : u ∈ T.X) (hv : v ∈ T.Y) :
    1/8 ≤ T.v v - T.v u ∧ T.v v - T.v u ≤ 1 :=
  ⟨T.wide _ hu _ hv,by linarith only [(T.normY _ hv).2,(T.normX _ hu).1]⟩

theorem apart (hu : u ∈ T.X) (hv : v ∈ T.Y) : 0 < T.v v - T.v u :=
  lt_of_lt_of_le (by norm_num) (T.wide _ hu _ hv)

theorem rectangle (hu : u ∈ T.X) (hu' : u' ∈ T.X) (hv : v ∈ T.Y) (hv' : v' ∈ T.Y) :
    (T.v v' - T.v u') * (T.f (T.idx u' v') - T.f (T.idx u v)) =
      (T.v v - T.v u') * (T.f (T.idx u' v) - T.f (T.idx u v)) +
      (T.v v' - T.v u) * (T.f (T.idx u v') - T.f (T.idx u v)) := by
  linarith only [T.formula hu hv,T.formula hu' hv,T.formula hu hv',T.formula hu' hv']

end Table

end Directions.BandGap.Lift.Polar
