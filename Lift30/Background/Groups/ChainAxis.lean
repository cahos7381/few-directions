module

public import Lift30.Background.Groups.ChainErase

/-!
# Counting invariant subsets of an involution with up to two fixed vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Brace

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
open Symmetry
structure Mirror (T : Finset ℂ) (F : PlaneMap) : Prop where
  maps : ∀ z∈T, F z∈T
  twice : ∀ z∈T, F (F z)=z

def noFix (N n : ℕ) := Cycles.count N n 2

def oneFix (N n : ℕ) := noFix (N-1) n+noFix (N-1) (n-1)

def twoFix (N n : ℕ) := oneFix (N-1) n+oneFix (N-1) (n-1)

namespace Mirror
variable (f : Mirror T F)
include f

theorem erase (he : F x=x) : Mirror (T.erase x) F := by
  refine ⟨?_,fun z hz => f.twice _ (mem_erase.mp hz).2⟩
  intro z hz
  obtain ⟨hn,ht⟩ := mem_erase.mp hz
  exact mem_erase.mpr ⟨fun h => hn (F.injective (h.trans he.symm)),f.maps _ ht⟩

theorem free (hf : ∀ x∈T, F x≠x) (n) :
    (Phase.fixedSets T n F).card=noFix T.card n := by
  have hu : Cycles.Uniform T F 2 := by
    refine ⟨by decide,F.injective,f.maps,f.twice,?_⟩
    intro z hz i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hh := hf z hz
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · rfl
    · exact (hh he.symm).elim
    · exact (hh he).elim
    · rfl
  exact hu.fixed_count n

theorem single (hx : x∈T) (he : F x=x) (hs : ∀ z∈T, F z=z → z=x) (hn : 0<n) :
    (Phase.fixedSets T n F).card=oneFix T.card n := by
  have h : ∀ z∈T.erase x, F z≠z := fun z hz hf =>
    (mem_erase.mp hz).1 (hs z (mem_erase.mp hz).2 hf)
  rw [split_vertex hn hx he,(f.erase he).free h,(f.erase he).free h,card_erase_of_mem hx,oneFix]

theorem pair (hx : x∈T) (hy : y∈T) (hxy : x≠y) (he : F x=x) (hg : F y=y)
    (hs : ∀ z∈T, F z=z → z=x ∨ z=y) (hn : 2≤n) :
    (Phase.fixedSets T n F).card=twoFix T.card n := by
  have h : ∀ z∈T.erase x, F z=z → z=y := fun z hz hf =>
    (hs z (mem_erase.mp hz).2 hf).resolve_left (mem_erase.mp hz).1
  have hh := mem_erase.mpr ⟨hxy.symm,hy⟩
  rw [split_vertex (by omega) hx he,(f.erase he).single hh hg h (by omega),
    (f.erase he).single hh hg h (by omega),card_erase_of_mem hx,twoFix]

end Mirror

end Turn.Brace

end Directions
