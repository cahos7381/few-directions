/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalWindows

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A kernel-evaluable finite search using homogeneous integer vectors. -/

namespace IndexedSpokes

namespace RatWindow


/-- Cartesian coordinates x/d and y/d, allowing denominators of either sign. -/
structure V where
  x : ℤ
  y : ℤ
  d : ℤ
  deriving Repr

namespace V

instance : Add V := ⟨fun a b => ⟨a.x*b.d+b.x*a.d,a.y*b.d+b.y*a.d,a.d*b.d⟩⟩
instance : Sub V := ⟨fun a b => ⟨a.x*b.d-b.x*a.d,a.y*b.d-b.y*a.d,a.d*b.d⟩⟩

def cross (a b : V) := a.x*b.y-a.y*b.x

def hit (x y u v : V) : V :=
  let h := cross (x-y) v
  let e := cross u v
  ⟨h*u.x-e*y.d*x.x,h*u.y-e*y.d*x.y,x.d*y.d*e⟩

def matchesAt (a b : V) : Bool :=
  b.d != 0 && a.x*b.d == b.x*a.d && a.y*b.d == b.y*a.d

def above (a : V) : Bool := decide (0 < a.y*a.d)
def ordered (a b : V) : Bool := decide (0 < a.cross b*a.d*b.d)
def inside (a b : V) : Bool := decide (0 < a.y * a.cross b * b.d)

end V

def fixed (f : ℕ → V) (i m : ℕ) : List V :=
  (List.range' (i+1) (m-(i+1))).flatMap fun k => [f (k-1) + f k, f k]

def sums (f : ℕ → V) (i m : ℕ) := fixed f i m ++ [f (m-1)+f m]
def lines (f : ℕ → V) (i m : ℕ) := fixed f i m ++ [f (m-1)-f i]

def targets (f : ℕ → V) (m : ℕ) : List V :=
  ((List.range 3).filter (fun j => j != m-2)).flatMap fun j =>
    (lines f (m-2) m).flatMap fun u =>
      (lines f j m).map fun v => V.hit (f (m-2)) (f j) u v

def onList (a : V) (D : List V) : Bool := D.any (fun u => a.cross u == 0)

def allowed (f : ℕ → V) (m : ℕ) : Bool :=
  (f m).above && (f (m-1)).ordered (f m) &&
  (List.range (m-1)).all (fun i => onList (f i + f m) (sums f i m)) &&
  (List.range m).all (fun i =>
    let v := f i - f m
    !(v.inside (f m)) || onList v (sums f 0 m))

def push (f : ℕ → V) (m : ℕ) (v : V) (i : ℕ) : V := if i=m then v else f i

/-- Every step lists representatives of the still possible next vectors. A leaf
certifies that the desired two additional vectors have already appeared. -/
inductive Plan where
  | done
  | step (children : List (V × Plan))

def verify (S : List (V × V)) : ℕ → (ℕ → V) → ℕ → Plan → Bool
  | 0, _, _, _ => false
  | _+1, f, m, .done =>
    decide (6 ≤ m) && S.any (fun p => (f 4).matchesAt p.1 && (f 5).matchesAt p.2)
  | fuel+1, f, m, .step children =>
    decide (4 ≤ m ∧ m < 9) &&
    (targets f m).all (fun a =>
      !allowed (push f m a) m || children.any (fun c => a.matchesAt c.1)) &&
    children.all (fun c => verify S fuel (push f m c.1) (m+1) c.2)

def initial (z w : V) : ℕ → V
  | 0 => ⟨1,0,1⟩
  | 1 => ⟨0,1,1⟩
  | 2 => z
  | _ => w

end RatWindow

end IndexedSpokes

end Directions.Critical
