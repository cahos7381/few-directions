/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridWitness
public import Grid31.Grid.GridRealInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! The real equations of the extremal parabolas. -/

variable {N : ℕ} {S : Points} {F : Form ℤ}

@[simp] theorem Form.real_val (F : Form ℤ) (i j : ℤ) :
    F.real.val i j = (F.val i j : ℝ) := by
  simp [real,val]

theorem Form.real_on (h : Lies F S) : OnReal F.real S := by
  intro i hi
  rw [Form.real_val,h i hi]
  simp

def reflection (N : ℕ) (b : Bool) (x : ℝ) : ℝ := if b then (N:ℝ)-x else x

def direction (b : Bool) : ℝ := if b then -1 else 1

theorem reflection_inv (N : ℕ) (b : Bool) (x a : ℝ) :
    x = direction b*(reflection N b x-a)+reflection N b a := by
  cases b <;> simp [direction,reflection]

theorem reflection_cast (N : ℕ) (b : Bool) (x : ℤ) :
    reflection N b (x:ℝ) = (flip N b x : ℝ) := by
  cases b <;> simp [reflection,flip]

theorem pick_cast (b : Bool) (x y : ℤ) : pick b (x:ℝ) (y:ℝ) = ((pick b x y : ℤ) : ℝ) := by
  cases b <;> rfl

/-- One variable occurs quadratically and the other linearly. -/
def axisForm (b : Bool) (A B C D : ℝ) : Form ℝ :=
  if b then ⟨0,0,A,C,B,D⟩ else ⟨A,0,0,B,C,D⟩

theorem axisForm_val (b : Bool) (A B C D x y : ℝ) :
    (axisForm b A B C D).val x y =
    A*(pick b x y)^2+B*pick b x y+C*pick b y x+D := by
  cases b <;> simp [Form.val,axisForm,pick]
  ring

theorem axisForm_disc (b : Bool) (A B C D : ℝ) :
    (axisForm b A B C D).disc = -A*C^2 := by
  cases b <;> simp [Form.disc,axisForm]

namespace Shape

variable (p : Shape N)

def X (x y : ℝ) := reflection N p.rx (pick p.swap x y) - p.x0
def Y (x y : ℝ) := reflection N p.ry (pick p.swap y x) - p.y0

theorem X_cast (i : ℤ × ℤ) : p.X i.1 i.2 = (p.x i-p.x0 : ℤ) := by
  simp [X,x,horizontal,pick_cast,reflection_cast]

theorem Y_cast (i : ℤ × ℤ) : p.Y i.1 i.2 = (p.y i-p.y0 : ℤ) := by
  simp [Y,y,vertical,pick_cast,reflection_cast]

/-- Equation of the curve in the original coordinates. -/
def eqn (x y : ℝ) : ℝ := p.X x y * (p.X x y - p.K) - 6*(p.K:ℝ)^2*p.Y x y

def Matches (G : Form ℝ) : Prop :=
  ∃ a : ℝ, a ≠ 0 ∧ ∀ x y : ℝ, G.val x y = a*p.eqn x y

theorem on_trace {G : Form ℝ} (hm : p.Matches G) : OnReal G p.trace := by
  obtain ⟨a,_,ha⟩ := hm
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  have hx : p.X (p.point t).1 (p.point t).2 = (p.K:ℝ)*t := by
    rw [p.X_cast,p.x_point]
    push_cast
    ring
  have hy : 6*p.Y (p.point t).1 (p.point t).2 = (t:ℝ)*((t:ℝ)-1) := by
    rw [p.Y_cast,p.y_point]
    exact_mod_cast (p.height_bounds ht).2.2
  rw [ha,eqn,hx]
  linear_combination -a*(p.K:ℝ)^2*hy

/-- An explicit polynomial with these zeroes, for every allowable placement. -/
def model : Form ℝ :=
  let x := reflection N p.rx 0 - p.x0
  let y := reflection N p.ry 0 - p.y0
  axisForm p.swap 1 (direction p.rx*(2*x-p.K)) (-6*(p.K:ℝ)^2*direction p.ry)
    (x*(x-p.K)-6*(p.K:ℝ)^2*y)

theorem model_nonsingular : p.model.disc ≠ 0 := by
  have hp : (p.K:ℝ) ≠ 0 := by exact_mod_cast p.pos.ne'
  dsimp only [model]
  rw [axisForm_disc]
  cases p.ry <;> simp [direction,hp]

theorem model_matches : p.Matches p.model := by
  refine ⟨1,one_ne_zero,?_⟩
  intro x y
  dsimp only [model]
  rw [axisForm_val,eqn,X,Y]
  cases p.rx <;> cases p.ry <;> simp [reflection,direction] <;> ring

end Shape

end Directions.Grid
