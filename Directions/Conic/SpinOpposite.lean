module

public import Directions.Conic.SpinShort

/-!
# Two short arcs related by central symmetry
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

def pairedArc (g : ℂ) (k : ℕ) := arc g k ∪ (arc g k).image (-·)

theorem power_separate (hg : IsPrimitiveRoot g (2*h)) (hi : i<h) (hj : j<h) :
    g^i ≠ -(g^j) := by
  intro he
  rw [←neg_one_mul,←half_neg hg (by omega),←pow_add] at he
  have := hg.pow_inj (by omega) (by omega) he
  omega

theorem mem_paired {p : ℂ} :
    p∈pairedArc g k ↔ ∃ i<k, g^i=p ∨ -(g^i)=p := by
  constructor
  · intro hp
    rcases mem_union.mp hp with hh|hh
    · obtain ⟨i,hi,rfl⟩ := mem_arc.mp hh
      exact ⟨i,hi,.inl rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
    exact ⟨i,hi,.inr rfl⟩
  rintro ⟨i,hi,rfl|rfl⟩
  · exact mem_union_left _ (mem_arc.mpr ⟨_,hi,rfl⟩)
  exact mem_union_right _ (mem_image_of_mem _ (mem_arc.mpr ⟨_,hi,rfl⟩))

theorem paired_unit (hg : IsPrimitiveRoot g (2*h)) (hh : 0<h) (k : ℕ) :
    pairedArc g k⊆roots (2*h) := by
  intro x hx
  rcases mem_union.mp hx with he|he
  · exact arc_sub hg (by omega) _ he
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  rw [mem_roots (by omega),Even.neg_pow (even_two_mul h),←mem_roots (by omega)]
  exact arc_sub hg (by omega) _ hz

theorem paired_size (hg : IsPrimitiveRoot g (2*h)) (hk : k≤h) :
    (pairedArc g k).card=2*k := by
  have hd : Disjoint (arc g k) ((arc g k).image (-·)) := by
    apply disjoint_left.mpr
    intro x hx he
    obtain ⟨y,hy,he⟩ := mem_image.mp he
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_arc.mp hy
    exact power_separate hg (by omega) (by omega) he.symm
  rw [pairedArc,card_union_of_disjoint hd,card_image_of_injective _ neg_injective,
    size_arc hg (by omega),two_mul]

end Turn

end Directions
