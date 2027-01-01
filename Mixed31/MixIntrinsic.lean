/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixAxisUnique
public import Mixed31.MiUnanchored

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Label IntermediateField Shape Toric.Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid (d+1))} {u x y τ : ℂ}
variable {q : Fin d → ℂ} {L U : Finset ℂ}
variable {d' f' : ℕ} {q' : Fin d' → ℂ} {B' : Finset (Grid (d'+1))} {u' : ℂ}

/-- The dimension, phase order and lattice volume are intrinsic. The
marked algebraic direction is determined up to sign in the free lattice. -/
theorem Coordinates.invariants (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B')
    {N' : ℕ}
    (ht : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1))
      atTop (𝓝 ((N:ℝ)/(d+1).factorial)))
    (ht' : Tendsto (fun n : ℕ => ((n • B').card:ℝ)/(n:ℝ)^(d'+1))
      atTop (𝓝 ((N':ℝ)/(d'+1).factorial))) :
    d=d' ∧ f=f' ∧ N=N' ∧
    (∃ τ : ℂ, τ^f=1 ∧ (u'=τ*u ∨ u'=τ*u⁻¹)) ∧
    (∀ n : ℕ, (n • B).card=(n • B').card) ∧
    ∃ E : Grid (d+1) ≃ₗ[ℤ] Grid (d'+1), B.image E=B' ∧
      (E (unit 0)=unit 0 ∨ E (unit 0) = -unit 0) ∧
      ∀ a, (mono (Fin.cons u q) a)^f=(mono (Fin.cons u' q') (E a))^f := by
  obtain ⟨E,hE,hv⟩ := h.isomorphism h'
  exact ⟨h.transition_dimension h',h.transition_order_eq h',h.normalized_eq h' ht ht',h.axis_unique h',
    h.transition_sum_card h',E,hE,h.transition_axis h' hv,hv⟩

end Mixed

end ComplexGap


end Directions.Critical
