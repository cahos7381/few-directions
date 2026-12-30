module

public import Addenda.Limits.ScaleMap

/-!
# Cramer coordinates of an affine triangular frame
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Scale

open scoped Classical
open Gauge Parcel Atlas
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l o r₁ r₂ : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ} {g : α → ι → ℂ}

def anchored (x y : ι → ℂ) (o i j : ι) :=
  x o = 0 ∧ y o = 0 ∧ x i = 1 ∧ y i = 0 ∧ x j = 0 ∧ y j = 1

theorem anchored.area (ha : anchored x y o i j) : wedge x y o i j = 1 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ha
  simp [wedge,h₁,h₂,h₃,h₄,h₅,h₆]

def row₁ (x y : ι → ℂ) (o i j k : ι) := wedge x y o k j / wedge x y o i j

def row₂ (x y : ι → ℂ) (o i j k : ι) := wedge x y o i k / wedge x y o i j

theorem cram (h : wedge x y o i j ≠ 0) :
    anchored (row₁ x y o i j) (row₂ x y o i j) o i j := by
  unfold anchored row₁ row₂
  exact ⟨by simp [wedge],by simp [wedge],div_self h,by simp [wedge],
    by simp [wedge],div_self h⟩

theorem coordinates (h : wedge x y o i j ≠ 0) :
    data x y (row₁ x y o i j) (row₂ x y o i j) := by
  let D := wedge x y o i j
  let a := (y j-y o)/D
  let b := (x o-x j)/D
  let c := (y o-y i)/D
  let d := (x i-x o)/D
  refine ⟨a,b,c,d,-(a*x o+b*y o),-(c*x o+d*y o),?_,?_,?_⟩
  · have he : a*d-b*c = D/(D*D) := by
      dsimp only [a,b,c,d]
      rw [div_mul_div_comm,div_mul_div_comm,←sub_div]
      congr 1
      unfold D wedge
      ring
    rw [he]
    exact div_ne_zero h (mul_ne_zero h h)
  · funext k
    unfold row₁ linear a b D
    rw [show wedge x y o k j=(x k-x o)*(y j-y o)-(x j-x o)*(y k-y o) from rfl]
    ring
  funext k
  unfold row₂ linear c d D
  rw [show wedge x y o i k=(x i-x o)*(y k-y o)-(x k-x o)*(y i-y o) from rfl]
  ring

theorem anchored.spans (ha : anchored x y o i j)
    (ho : o∈S) (hi : i∈S) (hj : j∈S) : Gauge.spans S x y :=
  ⟨o,ho,i,hi,j,hj,by rw [ha.area];exact one_ne_zero⟩

theorem exists_anchor (h : spans S x y) :
    ∃ o∈S, ∃ i∈S, ∃ j∈S, ∃ u v, data x y u v ∧ anchored u v o i j := by
  obtain ⟨o,ho,i,hi,j,hj,hn⟩ := h
  exact ⟨o,ho,i,hi,j,hj,_,_,coordinates hn,cram hn⟩

end Scale

end Directions
