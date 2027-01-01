/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer

/-! Finite systems of affine equations with a prescribed truth
pattern. The active columns form a finite set in a fixed index type. -/

variable {R I J K : Type*} [CommRing R] [Field K]

def linear (φ : R →+* K) (s : Finset I) (a : J → I → R) (x : I → K) (j : J) :=
  ∑ i∈s, φ (a j i)*x i

def residual (φ : R →+* K) (s : Finset I) (a : J → I → R)
    (b : J → R) (x : I → K) (j : J) := linear φ s a x j-φ (b j)

def soluble (φ : R →+* K) (s : Finset I) (a : J → I → R)
    (b : J → R) (u : J → Prop) :=
  ∃ x : I → K, ∀ j, residual φ s a b x j=0 ↔ u j

theorem empty (φ : R →+* K) (a : J → I → R) (b : J → R) (u : J → Prop) :
    soluble φ ∅ a b u ↔ ∀ j, φ (b j)=0 ↔ u j := by
  constructor
  · rintro ⟨x,hx⟩
    simpa [residual,linear] using hx
  intro h
  exact ⟨fun _ => 0,by simpa [residual,linear] using h⟩

theorem inserted (φ : R →+* K) {s : Finset I} {i : I} (hi : i∉s)
    (a : J → I → R) (b : J → R) (x : I → K) (j : J) :
    residual φ (insert i s) a b x j=φ (a j i)*x i+residual φ s a b x j := by
  rw [residual,linear,sum_insert hi,add_sub_assoc]
  rfl

theorem replace (φ : R →+* K) {s : Finset I} {i : I} (hi : i∉s)
    (a : J → I → R) (b : J → R) (x : I → K) (t : K) (j : J) :
    residual φ (insert i s) a b (Function.update x i t) j=
      φ (a j i)*t+residual φ s a b x j := by
  rw [inserted φ hi,Function.update_self,residual,residual,linear,linear]
  congr 2
  exact sum_congr rfl fun l hl => by rw [Function.update_of_ne (fun h : l=i => hi (h ▸ hl))]

def cross (a : J → I → R) (i : I) (p : J) (b : J → R) (j : J) :=
  a p i*b j-a j i*b p

def pivot (a : J → I → R) (i : I) (p : J) (j : J) (l : I) :=
  cross a i p (fun h => a h l) j

theorem cross_residual (φ : R →+* K) (s : Finset I) (i : I)
    (a : J → I → R) (b : J → R) (x : I → K) (p j : J) :
    residual φ s (pivot a i p) (cross a i p b) x j =
      φ (a p i)*residual φ s a b x j-φ (a j i)*residual φ s a b x p := by
  simp only [residual,linear,pivot,cross,map_sub,map_mul,sub_mul,mul_assoc,
    sum_sub_distrib,←mul_sum]
  ring

end Directions.Critical.ComplexGap.Transfer
