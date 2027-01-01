/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Cube.CubeLog

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Cube

/-! Directed internal edges of an arbitrary induced Boolean cube.
The induction may leave an arbitrary set of coordinates unused. -/

open Real

variable {ι : Type} {A : Finset ℂ} {e : ℕ}

def toggle (i : ι) (b : ι → Bool) (j : ι) := if j=i then !(b j) else b j

theorem toggle_twice (i : ι) : Function.Involutive (toggle i) := by
  intro b
  funext j
  by_cases h : j=i <;> simp [toggle,h]

def side (C : Finset (ι → Bool)) (i : ι) (t : Bool) := C.filter fun b => b i=t
def edges (C : Finset (ι → Bool)) (i : ι) := C.filter fun b => toggle i b ∈ C

variable (C : Finset (ι → Bool)) (i j : ι)

theorem side_sum : (side C i false).card + (side C i true).card = C.card := by
  simpa [side] using card_filter_add_card_filter_not (s:=C) (fun b => b i=false)

theorem cross_bound (t : Bool) : (edges C i).card ≤ 2*(side C i t).card := by
  have hm (u : Bool) : (side (edges C i) i u).card ≤ (side C i t).card := by
    by_cases h : u=t
    · subst u
      exact card_le_card fun _ hx =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    apply card_le_card_of_injOn (toggle i) _ (toggle_twice i).injective.injOn
    intro b hb
    obtain ⟨he,hb⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨(mem_filter.mp he).2,?_⟩
    simp only [toggle,hb]
    cases t <;> cases u <;> simp_all
  rw [←side_sum (edges C i) i,two_mul]
  exact Nat.add_le_add (hm _) (hm _)

theorem edge_part (h : j≠i) (t : Bool) :
    side (edges C j) i t = edges (side C i t) j := by
  ext b
  simp only [side,edges,mem_filter,toggle,ite_eq_right (Ne.symm h)]
  tauto

theorem parts (h : j≠i) :
    (edges C j).card = (edges (side C i false) j).card + (edges (side C i true) j).card := by
  rw [←edge_part _ _ _ h,←edge_part _ _ _ h,side_sum]

end Cube

end ComplexGap

end Directions.Critical
