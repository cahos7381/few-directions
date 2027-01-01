/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedNormalized
public import Mixed31.Coordinates.MixedProduct
public import Mixed31.Algebraic.MixAlgShape

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The phase factor cancels after switching to lattice growth. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

open Real Polynomial

theorem Coordinates.columns_upper (h : Coordinates L u q f B)
    {κ a : ℝ} {r w : ℕ} {S : Finset Chart} {P : ℤ[X]}
    (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1)) atTop (𝓝 κ))
    (hP : P≠0) (hz : aeval u P=0) (v : Fin r → ℂ) (b : Fin w → ℂ)
    (hb : ∀ i : Fin r,∀ z∈Shape.phases f,z*v i ∈ Submodule.span ℚ⟮u⟯ (Set.range b))
    (ha : ∀ g∈S,g.1∈insert 1 L) (ht : ∀ g∈S,g.2∈Submodule.span ℤ (Shape.Words L v))
    (hl : w*log (Two.M P)*κ*((d:ℝ)+1)^(d+1)<a) (s : ℕ) :
    ∀ᶠ k : ℕ in atTop,∀ W : Finset ℂ,W.card≤s →
      ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧ (((Two.joint S A).card:ℝ)/k)^(d+1)*log k<a := by
  have hf := h.pos
  have hκ : 0<κ := by
    obtain ⟨μ,hμ,ht',_⟩ := h.growth
    exact hμ.trans_eq (tendsto_nhds_unique ht' hg)
  have hu : u∈Shape.generated L := by simpa using h.free 0
  refine MixedMahler.shape_span (Nat.succ_pos d) (by positivity) (h.transfer hg)
    h.nonzero hu h.infinite hP hz h.pos h.roots v b hb ha ht ?_ s
  apply lt_of_eq_of_lt _ hl
  unfold MixedMahler.cost
  push_cast
  field_simp

end Mixed

end ComplexGap

end Directions.Critical
