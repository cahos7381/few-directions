/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Specialization.TransferBasic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer

/-! Elimination with and without a mandatory pivot. Multiplication and
subtraction suffice for constructing the reduced systems. -/

variable {R I J K : Type*} [CommRing R] [Field K] {φ : R →+* K}
  {s : Finset I} {i : I} {a : J → I → R} {b : J → R} {u : J → Prop} {p : J}

theorem back (h : φ (a p i)≠0) (b : J → R) (s : Finset I) (x : I → K) (j : J) {t : K}
    (ht : φ (a p i)*t+residual φ s a b x p=0) :
    residual φ s (pivot a i p) (cross a i p b) x j=0 ↔
      φ (a j i)*t+residual φ s a b x j=0 := by
  have he : residual φ s a b x p= -(φ (a p i)*t) := by
    rw [←add_eq_zero_iff_eq_neg',ht]
  rw [cross_residual,he,show φ (a p i)*residual φ s a b x j-φ (a j i)* -(φ (a p i)*t)=
    φ (a p i)*(φ (a j i)*t+residual φ s a b x j) by ring]
  exact mul_eq_zero.trans (or_iff_right h)

theorem eliminate (hi : i∉s) (hp : u p) (h : φ (a p i)≠0) :
    soluble φ (insert i s) a b u ↔ soluble φ s (pivot a i p) (cross a i p b) u := by
  constructor
  · rintro ⟨x,hx⟩
    have ht := (hx p).mpr hp
    rw [inserted φ hi] at ht
    refine ⟨x,fun j => ?_⟩
    rw [back h b s x j ht,←inserted φ hi]
    exact hx j
  rintro ⟨x,hx⟩
  let t := -residual φ s a b x p/φ (a p i)
  have ht : φ (a p i)*t+residual φ s a b x p=0 := by
    rw [show t= -residual φ s a b x p/φ (a p i) from rfl,mul_div_cancel₀ _ h,neg_add_cancel]
  refine ⟨Function.update x i t,fun j => ?_⟩
  rw [replace φ hi,←back h b s x j ht]
  exact hx j

def trim (z : J → Prop) (a : J → I → R) (j : J) (l : I) :=
  if z j then a j l else 0

def rhs (z : J → Prop) (b : J → R) (j : J) :=
  if z j then b j else 1

theorem skip_column [Fintype J] [_root_.Infinite K] (hi : i∉s) {z : J → Prop}
    (hz : ∀ j, φ (a j i)=0 ↔ z j) (hu : ∀ j, u j → z j) :
    soluble φ (insert i s) a b u ↔ soluble φ s (trim z a) (rhs z b) u := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,fun j => ?_⟩
    by_cases hj : z j
    · have hh := hx j
      rw [inserted φ hi,(hz j).mpr hj,zero_mul,zero_add] at hh
      simpa [residual,linear,trim,rhs,hj] using hh
    simp [residual,linear,trim,rhs,hj,mt (hu j) hj]
  rintro ⟨x,hx⟩
  let bad (j : J) := -residual φ s a b x j/φ (a j i)
  obtain ⟨t,ht⟩ := _root_.Infinite.exists_notMem_finset (univ.image bad)
  refine ⟨Function.update x i t,fun j => ?_⟩
  rw [replace φ hi]
  by_cases hj : z j
  · rw [(hz j).mpr hj,zero_mul,zero_add]
    simpa [residual,linear,trim,rhs,hj] using hx j
  have hm : φ (a j i)≠0 := mt (hz j).mp hj
  refine ⟨fun he => (ht ?_).elim,fun h => (hj (hu j h)).elim⟩
  refine mem_image.mpr ⟨j,mem_univ _,?_⟩
  apply mul_left_cancel₀ hm
  rw [show bad j= -residual φ s a b x j/φ (a j i) from rfl,mul_div_cancel₀ _ hm]
  exact (eq_neg_of_add_eq_zero_left he).symm

end Directions.Critical.ComplexGap.Transfer
