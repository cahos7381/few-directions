/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderBasic
public import Atlas31.Asymmetric.LowModels
public import Critical31.Polynomial.CertSigns

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Order type of the golden and cubic tripods. -/

namespace System

namespace TripodOrder

open Complex Cert OrderTypes

inductive Axis
  | a | b | c
inductive Radius
  | one | big | back | far

abbrev Mark := Option (Axis × Radius)
def marks : List Mark :=
  none :: [Axis.a,.b,.c].flatMap fun i =>
    [Radius.one,.big,.back,.far].map fun j => some (i,j)

def Axis.val : Axis → ℂ
  | .a => 1
  | .b => -I
  | .c => I-1

def Radius.val (q t : ℝ) : Radius → ℝ
  | .one => 1
  | .big => q
  | .back => -t
  | .far => -(t*q)

def place (q t : ℝ) : Mark → ℂ
  | none => 0
  | some (i,j) => j.val q t • i.val

variable {q t u : ℝ}

theorem enumerate (h : Tripod.Valid q t) :
    Enumerates marks (place q t) (Tripod.shape q t) := by
  refine ⟨?_,h.card.symm⟩
  ext z
  rw [Tripod.mem_shape,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨m,_,rfl⟩
    rcases m with _|⟨i,j⟩
    · exact Or.inl rfl
    right
    refine ⟨i.val,?_,j.val q t,?_,rfl⟩
    · cases i <;> simp [Tripod.axes,Axis.val]
    cases j <;> simp [Tripod.coeffs,Radius.val]
  rintro (rfl|⟨x,hx,a,ha,rfl⟩)
  · exact ⟨none,List.mem_cons_self,rfl⟩
  have hi : ∃ i : Axis, i.val=x := by
    rcases Tripod.axes_cases hx with rfl|rfl|rfl
    · exact ⟨.a,rfl⟩
    · exact ⟨.b,rfl⟩
    exact ⟨.c,rfl⟩
  have hj : ∃ j : Radius, j.val q t=a := by
    rcases Tripod.mem_coeffs.mp ha with rfl|rfl|rfl|rfl
    · exact ⟨.one,rfl⟩
    · exact ⟨.big,rfl⟩
    · exact ⟨.back,rfl⟩
    exact ⟨.far,rfl⟩
  obtain ⟨i,rfl⟩ := hi
  obtain ⟨j,rfl⟩ := hj
  exact ⟨some (i,j),by cases i <;> cases j <;> simp [marks],rfl⟩

def A := Poly.X + 2
def B := Poly.X + 5
def C := Poly.X + Poly.X + 7

def D (u : ℝ) := (u+2)*(u+5)

def radius : Radius → Poly
  | .one => A*B
  | .big => B*B
  | .back => -(A*C)
  | .far => -(B*C)

theorem radius_at (ht : (2-t)*u = 5*t-7) (hq : t*q=q+1) (j : Radius) :
    (radius j).At u (D u * j.val q t) := by
  have ha : A.At u (u+2) := (Poly.atX u).add (by simpa using! Poly.atInt u 2)
  have hb : B.At u (u+5) := (Poly.atX u).add (by simpa using! Poly.atInt u 5)
  have hc : C.At u (u+u+7) :=
    ((Poly.atX u).add (Poly.atX u)).add (by simpa using! Poly.atInt u 7)
  have he : (u+2)*q=u+5 := by linear_combination q*ht + (u+5)*hq
  cases j with
  | one => simpa only [D,Radius.val,mul_one,radius] using ha.mul hb
  | big =>
    rw [Radius.val,show D u*q = (u+5)*(u+5) by unfold D;linear_combination (u+5)*he]
    exact hb.mul hb
  | back =>
    rw [Radius.val,show D u*(-t) = -((u+2)*(u+u+7)) by unfold D;linear_combination (u+2)*ht]
    exact (ha.mul hc).neg
  | far =>
    rw [Radius.val,show D u*(-(t*q)) = -((u+5)*(u+u+7)) by
      unfold D;linear_combination -(u+5)*(u+2)*hq - (u+5)*he]
    exact (hb.mul hc).neg

def symbol : Mark → Poly × Poly
  | none => (0,0)
  | some (.a,j) => (radius j,0)
  | some (.b,j) => (0,-radius j)
  | some (.c,j) => (-radius j,radius j)

theorem symbol_at (ht : (2-t)*u = 5*t-7) (hq : t*q=q+1) (x : Mark) :
    (symbol x).1.At u (D u*(place q t x).re) ∧
    (symbol x).2.At u (D u*(place q t x).im) := by
  rcases x with _|⟨i,j⟩
  · simpa [symbol,place] using Poly.at0 u
  have hh := radius_at ht hq j
  have hn := hh.neg
  cases i <;> simp [symbol,place,Axis.val,Poly.at0,hh,hn]

def area (x y z : Mark) : Poly :=
  ((symbol y).1 - (symbol x).1)*((symbol z).2 - (symbol x).2) -
  ((symbol y).2 - (symbol x).2)*((symbol z).1 - (symbol x).1)

theorem area_at (ht : (2-t)*u = 5*t-7) (hq : t*q=q+1) (x y z : Mark) :
    (area x y z).At u (D u ^ 2 * turn (place q t x) (place q t y) (place q t z)) := by
  obtain ⟨hx,hx'⟩ := symbol_at ht hq x
  obtain ⟨hy,hy'⟩ := symbol_at ht hq y
  obtain ⟨hz,hz'⟩ := symbol_at ht hq z
  have he := ((hy.sub hx).mul (hz'.sub hx')).sub ((hy'.sub hx').mul (hz.sub hx))
  unfold area
  convert he using 1
  simp only [turn,det,Complex.sub_re,Complex.sub_im]
  ring

end TripodOrder

end System


end Directions.Critical
