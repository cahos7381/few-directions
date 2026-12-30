module

public import Addenda.Limits.BandGapUniformFits

/-!
# Uniform finite power-law control under the strict three-halves hypothesis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {P S : Finset ℂ} {C α D β δ r : ℝ} {M N : ℕ}

/-- A common positive exponent across all large samples under the strict
three-halves inequality. The result is unconditional on the shape of the sample. -/
theorem uniform_sharp :
    ∃ (N : ℕ) (C α : ℝ), 1 ≤ C ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ P : Finset ℂ, General P → Isotropic P → N ≤ P.card →
        2*(lines P).card + 3 < 3*P.card → Frost.DiskCount P C α := by
  obtain ⟨M,hM⟩ := uniform_nochief
  have ha := tolerance_pos M
  have hb : tolerance M ≤ 1 := by rw [tolerance,div_le_iff₀ (by positivity)]; simp
  have hc : 1 ≤ (M:ℝ)+24 := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  refine ⟨max (M+3) 1152000000,(M:ℝ)+24,tolerance M,hc,ha,hb,?_⟩
  intro P hg hi hn hm
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  by_cases he : Chief P 2
  · have hf := chief_fits_large hg hn₂ hm he
    exact disk_weaken (fits_disk_count (by omega) hi hf (by omega)) hc
      (by linarith [Nat.cast_nonneg (α:=ℝ) M]) ha hb
  exact disk_weaken (hM P hg hi hn₁ he (sharp_ratio hm ha)) hc
    (by linarith) ha le_rfl

end BandGap

end Directions
