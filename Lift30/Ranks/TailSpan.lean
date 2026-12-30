/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailCharts

/-!
# Local affine coordinates are eventually integral away from the small primes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap

variable {K ι : Type*} [Field K] [NumberField K] {Q : ι → K × K}

omit [NumberField K] in
theorem span_formula {X Y Z : K × K} (h : det X Y Z ≠ 0) (U : K × K) :
    spans (det X U Z / det X Y Z) (det X Y U / det X Y Z) X Y Z U := by
  unfold spans affine
  constructor <;> field_simp <;> unfold det <;> ring

theorem eventual_span (Q : ι → K × K) (x y z u : ι) :
    ∀ᶠ N in atTop, det (Q x) (Q y) (Q z) ≠ 0 →
      ∃ a b, Outside N a ∧ Outside N b ∧ spans a b (Q x) (Q y) (Q z) (Q u) := by
  filter_upwards [outside_eventually (det (Q x) (Q u) (Q z)/det (Q x) (Q y) (Q z)),
    outside_eventually (det (Q x) (Q y) (Q u)/det (Q x) (Q y) (Q z))] with N ha hb hd
  exact ⟨_,_,ha,hb,span_formula hd _⟩

theorem finite_inside (g : Grid ι) (k : ℕ) (w : Window) :
    {x | inside g k w x}.Finite :=
  (Icc w.2 (w.2+k)).finite_toSet.preimage (g.injective w.1).injOn

theorem eventual_fits (Q : ι → K × K) (g : Grid ι) (k : ℕ) (w : Window) :
    ∀ᶠ N in atTop, Fits g Q k N w := by
  let S := (finite_inside g k w).toFinset
  have he : ∀ᶠ N in atTop, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ u ∈ S,
      det (Q x) (Q y) (Q z) ≠ 0 →
        ∃ a b, Outside N a ∧ Outside N b ∧ spans a b (Q x) (Q y) (Q z) (Q u) :=
    (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ =>
      (eventually_all_finset _).mpr fun z _ => (eventually_all_finset _).mpr fun u _ =>
        eventual_span Q x y z u
  have hi (x) (hx : inside g k w x) : x ∈ S := (Set.Finite.mem_toFinset _).mpr hx
  filter_upwards [he] with N hN x y z hx hy hz hd u hu
  exact hN x (hi _ hx) y (hi _ hy) z (hi _ hz) u (hi _ hu) hd

end Directions.BandGap.Lift.Tail
