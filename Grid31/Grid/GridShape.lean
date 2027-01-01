/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridBridge

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! All box-compatible copies of the extremal parabola. -/

/-- Swap the axes when the Boolean is true. -/
def pick {α : Type*} (b : Bool) (x y : α) := if b then y else x

def horizontal (b : Bool) (i : ℤ × ℤ) := pick b i.1 i.2
def vertical (b : Bool) (i : ℤ × ℤ) := pick b i.2 i.1

/-- Orientation, dilation and translation of the standard curve, with
the index of the first admissible vertical level and both horizontal margins. -/
structure Shape (N : ℕ) where
  swap : Bool
  rx : Bool
  ry : Bool
  K : ℕ
  x0 : ℤ
  y0 : ℤ
  first : ℕ
  pos : 0 < K
  place : Placement N first y0
  fit : (K:ℤ)*(extremity N first-1) ≤ x0 ∧ x0+(K:ℤ)*extremity N first ≤ (N:ℤ)

variable {S : Points} {N : ℕ} {F : Form ℤ} {X : ℤ × ℤ → ℤ}

/-- The quadratic coefficient is supported only on the first
oriented axis. -/
def Axis (F : Form ℤ) (b : Bool) : Prop :=
  if b then F.a = 0 ∧ F.b = 0 ∧ F.c ≠ 0 else F.c = 0 ∧ F.b = 0 ∧ F.a ≠ 0

namespace Shape

variable (p : Shape N)

def x (i : ℤ × ℤ) := flip N p.rx (horizontal p.swap i)
def y (i : ℤ × ℤ) := flip N p.ry (vertical p.swap i)

/-- Each eligible parameter occurs, with both coordinates in the correct orientation. -/
def Witness (S : Points) : Prop :=
  ∀ t ∈ parameters N p.y0, ∃ i ∈ S,
    p.x i = p.x0 + p.K*t ∧ 6*(p.y i-p.y0) = height t

theorem horizontal_bounds {t : ℤ} (ht : t ∈ parameters N p.y0) :
    0 ≤ p.x0 + p.K*t ∧ p.x0+p.K*t ≤ (N:ℤ) := by
  have hh := p.place.bounds ht
  have hx := p.fit
  have hp : 0 ≤ (p.K:ℤ) := Int.natCast_nonneg _
  constructor
  · linarith only [hx.1,mul_le_mul_of_nonneg_left hh.1 hp]
  · linarith only [hx.2,mul_le_mul_of_nonneg_left hh.2 hp]

theorem height_bounds {t : ℤ} (ht : t ∈ parameters N p.y0) :
    0 ≤ p.y0 + height t / 6 ∧ p.y0 + height t / 6 ≤ (N:ℤ) ∧
    6*((p.y0 + height t/6)-p.y0) = height t := by
  obtain ⟨y,hy,hy',he⟩ := mem_parameters.mp ht
  omega

/-- The standard construction for a given admissible placement. -/
def point (t : ℤ) : ℤ × ℤ :=
  let a := flip N p.rx (p.x0 + (p.K:ℤ)*t)
  let b := flip N p.ry (p.y0 + height t / 6)
  (pick p.swap a b,pick p.swap b a)

theorem x_point (t : ℤ) : p.x (p.point t) = p.x0 + p.K*t := by
  unfold x horizontal point
  cases p.swap <;> simp [pick,flip_twice]

theorem y_point (t : ℤ) : p.y (p.point t) = p.y0 + height t / 6 := by
  unfold y vertical point
  cases p.swap <;> simp [pick,flip_twice]

theorem point_inj : Function.Injective p.point := by
  intro t u he
  have hh := congrArg p.x he
  rw [p.x_point,p.x_point] at hh
  exact mul_left_cancel₀ (show (p.K:ℤ) ≠ 0 by exact_mod_cast p.pos.ne') (add_left_cancel hh)

def trace : Points := (parameters N p.y0).image p.point

theorem trace_card : p.trace.card = 2*count N := by
  rw [trace,card_image_of_injective _ p.point_inj,parameters_card,p.place.full]

theorem trace_inside : Inside N p.trace := by
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  have hx := flip_bounds (p.horizontal_bounds ht) p.rx
  have hy := p.height_bounds ht
  have hy' := flip_bounds ⟨hy.1,hy.2.1⟩ p.ry
  unfold point
  cases p.swap <;> simp [pick,hx,hy']

theorem witness_trace : p.Witness p.trace := by
  intro t ht
  refine ⟨_,mem_image_of_mem _ ht,p.x_point t,?_⟩
  rw [p.y_point]
  exact (p.height_bounds ht).2.2

def standard (hn : 25 ≤ N) : Shape N where
  swap := false
  rx := false
  ry := false
  K := 1
  x0 := extremity N 0-1
  y0 := 0
  first := 0
  pos := by decide
  place := Placement.zero _
  fit := by
    have hh := horizontal_fit hn (j:=count N-1) (by have := count_pos N;omega)
    simp only [extremity,Nat.zero_add,Nat.cast_one,one_mul]
    omega

end Shape

end Directions.Grid
