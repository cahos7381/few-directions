/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Entropy.MixedBudget
public import Toric31.Volume.TSBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed

/-! A common finite target for affine moves by the integer base and
the independent multipliers. More generally, the measured exponents
can be any finite subset of the Laurent lattice. -/

open Real
open Label (Grid mono unit corner)
variable {d r b C L e m : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ}

structure Frame (b : ℕ) (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) (C e : ℕ) where
  independent : AlgebraicIndependent ℚ q
  vectors : LinearIndependent (Label.field q) v
  step : ∀ j, Step A (C*e) (v j)
  target : Finset ℂ
  includeBase : A⊆target
  bound : target.card ≤ A.card+e
  offset : Fin (d+1) → ℂ
  into : ∀ i, A.image (fun x => factors b q i*x+offset i) ⊆ target

structure LatticeFrame (B : Finset (Grid (d+1))) (b : ℕ) (q : Fin d → ℂ) (v : Fin r → ℂ)
    (A : Finset ℂ) (C L e : ℕ) where
  independent : AlgebraicIndependent ℚ q
  vectors : LinearIndependent (Label.field q) v
  step : ∀ j, Step A (C*e) (v j)
  cheap : ∀ i, Action A (L*e) (factors b q i)
  target : Finset ℂ
  bound : target.card ≤ A.card+e
  offset : B → ℂ
  into : ∀ i : B, A.image (fun x => mono (factors b q) i.val*x+offset i) ⊆ target

theorem factor_ne (hb : 2≤b) (hi : AlgebraicIndependent ℚ q) (i : Fin (d+1)) :
    factors b q i≠0 := by
  cases i using Fin.cases with
  | zero => rw [factors,Fin.cons_zero];positivity
  | succ i => rw [factors,Fin.cons_succ];exact Label.base_ne hi i

theorem mono_unit {k : ℕ} (a : Fin k → ℂ) (i : Fin k) : mono a (unit i)=a i := by
  unfold mono unit
  rw [prod_eq_single i]
  · simp
  · intro j _ h; simp [h]
  simp

theorem mono_nonzero (hb : 2≤b) (hi : AlgebraicIndependent ℚ q) (n : Grid (d+1)) :
    mono (factors b q) n≠0 :=
  prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (factor_ne hb hi i)

theorem mono_plus (hb : 2≤b) (hi : AlgebraicIndependent ℚ q) (n u : Grid (d+1)) :
    mono (factors b q) (n+u)=mono (factors b q) u*mono (factors b q) n := by
  rw [add_comm n]
  simp only [mono,Pi.add_apply,zpow_add₀ (factor_ne hb hi _),prod_mul_distrib]

variable (h : Frame b q v A C e)

include h in
theorem Frame.action (hb : 2≤b) (i : Fin (d+1)) : Action A e (factors b q i) := by
  have hi := factor_ne hb h.independent i
  refine ⟨h.offset i,hi,fun x y he => mul_left_cancel₀ hi (add_right_cancel he),?_⟩
  apply (card_le_card (sdiff_subset_sdiff (h.into i) (Subset.refl _))).trans
  rw [card_sdiff_of_subset h.includeBase]
  have := h.bound
  omega

theorem Frame.available (i : Toric.Spike.standard (d+1)) :
    ∃ c : ℂ, A.image (fun x => mono (factors b q) i.val*x+c) ⊆ h.target := by
  rcases i with ⟨u,hu⟩
  rcases mem_insert.mp hu with rfl|hu
  · refine ⟨0,?_⟩
    simpa [mono] using h.includeBase
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  exact ⟨h.offset j,by rw [mono_unit];exact h.into j⟩

def Frame.lattice (hb : 2≤b) : LatticeFrame (Toric.Spike.standard (d+1)) b q v A C 1 e where
  independent := h.independent
  vectors := h.vectors
  step := h.step
  cheap := fun i => by rw [one_mul];exact h.action hb i
  target := h.target
  bound := h.bound
  offset := fun i => (h.available i).choose
  into := fun i => (h.available i).choose_spec

end Directions.Critical.ComplexGap.Mixed
