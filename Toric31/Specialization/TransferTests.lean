/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Specialization.TransferDirections
public import Toric31.Specialization.TransferForms

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer

/-! Linear tests for the incidence pattern and parallel classes
of any configuration whose heights belong to the coefficient ring. -/

open Form

variable {V R I : Type*} [CommRing R] [Fintype I]

def node (φ : R →+* ℂ) (P : V → Form R I) (H : V → R) (x : I → ℂ) (i : V) : Point :=
  (eval φ x (P i),φ (H i))

def compareX (P : V → Form R I) (v : V × V) := diff (P v.2) (P v.1)

def compareY (I : Type*) (H : V → R) (v : V × V) : Form R I :=
  lit (H v.1-H v.2)

def area (P : V → Form R I) (H : V → R) (v : (V × V) × (V × V)) :=
  diff (scale (H v.2.1-H v.2.2) (compareX P v.1))
    (scale (H v.1.1-H v.1.2) (compareX P v.2))

variable [Fintype V]

def tests (P : V → Form R I) (H : V → R) :=
  univ.image (compareX P) ∪ univ.image (compareY I H) ∪ univ.image (area P H)

variable {φ ψ : R →+* ℂ} {x y : I → ℂ} {P : V → Form R I} {H : V → R}
  (h : Agrees (tests P H) φ ψ x y)

include h

theorem Agrees.horizontal (i j : V) :
    eval φ x (P i)=eval φ x (P j) ↔ eval ψ y (P i)=eval ψ y (P j) := by
  have hx := h (compareX P (j,i))
    (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))
  simpa only [compareX,eval_diff,sub_eq_zero] using hx

theorem Agrees.vertical (i j : V) : φ (H i)=φ (H j) ↔ ψ (H i)=ψ (H j) := by
  have hy := h (compareY I H (i,j))
    (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))
  simpa only [compareY,eval_lit,map_sub,sub_eq_zero] using hy

theorem Agrees.point (i j : V) :
    node φ P H x i=node φ P H x j ↔ node ψ P H y i=node ψ P H y j := by
  simp only [node,Prod.mk.injEq,h.horizontal i j,h.vertical i j]

theorem Agrees.parallel (a b c d : V) :
    ComplexGap.slope (node φ P H x a) (node φ P H x b)=
      ComplexGap.slope (node φ P H x c) (node φ P H x d) ↔
    ComplexGap.slope (node ψ P H y a) (node ψ P H y b)=
      ComplexGap.slope (node ψ P H y c) (node ψ P H y d) := by
  have ha := h (area P H ((a,b),(c,d))) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  simp only [area,compareX,eval_diff,eval_scale,map_sub,sub_eq_zero] at ha
  rw [slope_eq,slope_eq]
  simp only [node,h.vertical a b,h.vertical c d]
  exact and_congr_right' (by simpa only [mul_comm] using ha)

theorem Agrees.count :
    (directions (univ.image (node φ P H x))).card=
      (directions (univ.image (node ψ P H y))).card :=
  direction_count _ _ h.point h.parallel

end Directions.Critical.ComplexGap.Transfer
