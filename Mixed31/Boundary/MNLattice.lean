/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNScore
public import Mixed31.Entropy.MixedLattice

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! A common finite target for affine moves by a distinguished multiplier and
the independent multipliers. More generally, the measured exponents
can be any finite subset of the Laurent lattice. -/

open Real
open Label (Grid mono unit corner)
variable {d r C L e m c D H : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A T : Finset ℂ}
  {K : IntermediateField ℚ ℂ} {u : ℂ} {ρ σ R : ℝ}

structure Frame (K : IntermediateField ℚ ℂ) (u : ℂ) (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) (C e : ℕ) where
  independent : AlgebraicIndependent K q
  vectors : LinearIndependent (IntermediateField.adjoin K (Set.range q)) v
  step : ∀ j, Step A (C*e) (v j)
  target : Finset ℂ
  includeBase : A⊆target
  bound : target.card ≤ A.card+e
  offset : Fin (d+1) → ℂ
  into : ∀ i, A.image (fun x => factors u q i*x+offset i) ⊆ target

structure LatticeFrame (B : Finset (Grid (d+1))) (K : IntermediateField ℚ ℂ) (u : ℂ) (q : Fin d → ℂ) (v : Fin r → ℂ)
    (A : Finset ℂ) (C L e : ℕ) where
  independent : AlgebraicIndependent K q
  vectors : LinearIndependent (IntermediateField.adjoin K (Set.range q)) v
  step : ∀ j, Step A (C*e) (v j)
  cheap : ∀ i, Action A (L*e) (factors u q i)
  target : Finset ℂ
  bound : target.card ≤ A.card+e
  offset : B → ℂ
  into : ∀ i : B, A.image (fun x => mono (factors u q) i.val*x+offset i) ⊆ target

variable (h : Frame K u q v A C e)

include h in
theorem Frame.action (hu : u≠0) (i : Fin (d+1)) : Action A e (factors u q i) := by
  have hi := factor_ne hu h.independent i
  refine ⟨h.offset i,hi,fun x y he => mul_left_cancel₀ hi (add_right_cancel he),?_⟩
  apply (card_le_card (sdiff_subset_sdiff (h.into i) (Subset.refl _))).trans
  rw [card_sdiff_of_subset h.includeBase]
  have := h.bound
  omega

theorem Frame.available (i : Toric.Spike.standard (d+1)) :
    ∃ c : ℂ, A.image (fun x => mono (factors u q) i.val*x+c) ⊆ h.target := by
  rcases i with ⟨w,hw⟩
  rcases mem_insert.mp hw with rfl|hw
  · refine ⟨0,?_⟩
    simpa [mono] using h.includeBase
  obtain ⟨j,_,rfl⟩ := mem_image.mp hw
  exact ⟨h.offset j,by rw [mono_unit];exact h.into j⟩

def Frame.lattice (hu : u≠0) : LatticeFrame (Toric.Spike.standard (d+1)) K u q v A C 1 e where
  independent := h.independent
  vectors := h.vectors
  step := h.step
  cheap := fun i => by rw [one_mul];exact h.action hu i
  target := h.target
  bound := h.bound
  offset := fun i => (h.available i).choose
  into := fun i => (h.available i).choose_spec

end Directions.Critical.ComplexGap.Mixed.Neigh
