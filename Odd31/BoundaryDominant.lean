/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryDichotomy

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! The near-minimum regime, stated for an arbitrary collinear subset. -/

open Complex

variable {P Q : Finset ℂ}

theorem dominant_subset (hp : ¬Collinear ℝ (P : Set ℂ)) (hc : (lines P).card ≤ P.card+1)
    (hs : Q ⊆ P) (hq : Collinear ℝ (Q : Set ℂ)) (hn : 2 ≤ Q.card)
    (hl : 1210*(P.card-Q.card) < Q.card) :
    ∃ F : PlaneMap, (∀ p∈Q, (F p).im=0) ∧ (Axial (P.image F) ∨ Rows (P.image F)) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
  have he : Q ⊆ sectionLine P x y :=
    fun _ hz => mem_section.mpr ⟨hs hz,collinear_zero hq hx hy hz⟩
  have hd := card_le_card he
  have hu := Nat.mul_le_mul_left (1210) (Nat.sub_le_sub_left hd P.card)
  obtain ⟨F,hF,h⟩ := dominant hp hc (hs hx) (hs hy) hxy (by omega)
  exact ⟨F,fun p hz => (hF p).mpr (mem_section.mp (he hz)).2,h⟩

theorem dominant_cover (hp : ¬Collinear ℝ (P : Set ℂ)) (hc : (lines P).card ≤ P.card+1)
    (hs : Q ⊆ P) (hq : Collinear ℝ (Q : Set ℂ)) (hn : 2 ≤ Q.card)
    (hl : 1210*(P.card-Q.card) < Q.card) :
    ∃ o u w : ℂ, u ≠ 0 ∧ w ≠ 0 ∧ ray u ≠ ray w ∧ (∀ p∈Q, ∃ t : ℝ, p=o+t • u) ∧
      (Axes P o u w ∨ ThreeParallel P o u w) := by
  obtain ⟨F,hF,h⟩ := dominant_subset hp hc hs hq hn hl
  have hf : F (F.symm 0)=0 := F.apply_symm_apply _
  refine ⟨F.symm 0,F.symm.linear 1,F.symm.linear I,F.symm.linear.map_ne_zero_iff.mpr one_ne_zero,
    F.symm.linear.map_ne_zero_iff.mpr I_ne_zero,independent_axes F.symm,?_,?_⟩
  · intro p hp
    refine ⟨(F p).re,?_⟩
    rw [←map_smul,show (F p).re • (1:ℂ) = F p by apply Complex.ext <;> simp [hF _ hp]]
    rw [←sub_zero (F p),←affine_sub,F.symm_apply_apply,add_sub_cancel]
  exact h.imp (axes_pulled hf) (parallel_pulled hf)



end Boundary

end Directions.Critical
