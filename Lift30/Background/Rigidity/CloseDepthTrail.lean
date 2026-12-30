module

public import Lift30.Background.Rigidity.CloseDepthBreaks

/-!
# Following an occupied fibre up to its first empty translate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin


def trail (v w : ℂ) (k : ℕ) := (range k).image fun i => v*w^i

theorem mem_trail : x∈trail v w k ↔ ∃ i<k, v*w^i=x := by simp [trail]

structure Trek (T : Finset ℂ) (v w : ℂ) (k : ℕ) : Prop where
  start : v∈T
  inside : trail v w k⊆T
  out : v*w^k∉T

theorem trek_exists (hv : v∈T) (h : ∃ k : ℕ, v*w^k∉T) : ∃ k, Trek T v w k := by
  refine ⟨Nat.find h,hv,?_,Nat.find_spec h⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_trail.mp hx
  exact not_not.mp (Nat.find_min h hi)

theorem Trek.pos (a : Trek T v w k) : 0<k := by
  by_contra! h
  exact a.out (by simpa [show k=0 by omega] using a.start)

theorem Trek.arrive (a : Trek T v w k) (_hi : i<k) (hj : j<k)
    (he : v*w^i=v*w^j) : ¬ i<j := by
  intro h
  have hx := a.inside (mem_trail.mpr ⟨i+(k-j),by omega,rfl⟩)
  rw [pow_add,←mul_assoc,he,mul_assoc,←pow_add,show j+(k-j)=k by omega] at hx
  exact a.out hx

theorem Trek.simple (a : Trek T v w k) (hi : i<k) (hj : j<k)
    (he : v*w^i=v*w^j) : i=j :=
  le_antisymm (le_of_not_gt (a.arrive hj hi he.symm)) (le_of_not_gt (a.arrive hi hj he))

theorem Trek.last (a : Trek T v w k) :
    v*w^(k-1)∈breaks T w := by
  have := a.pos
  exact mem_breaks.mpr ⟨a.inside (mem_trail.mpr ⟨_,by omega,rfl⟩),by
    rw [mul_assoc,←pow_succ,show k-1+1=k by omega];exact a.out⟩

theorem Trek.terminal (a : Trek T v w k) (hx : x∈trail v w k)
    (hb : x∈breaks T w) : x=v*w^(k-1) := by
  obtain ⟨i,hi,rfl⟩ := mem_trail.mp hx
  have he : ¬i+1<k := by
    intro h
    apply (mem_breaks.mp hb).2
    apply a.inside
    exact mem_trail.mpr ⟨i+1,h,by rw [pow_succ,mul_assoc]⟩
  rw [show k-1=i by omega]

theorem Trek.length (a : Trek T v w k) : (trail v w k).card=k := by
  rw [trail,card_image_of_injOn,card_range]
  exact fun _ hi _ hj he => a.simple (mem_range.mp hi) (mem_range.mp hj) he

end Turn.Rim

end Directions
