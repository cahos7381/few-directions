module

public import Directions.Staircase.JamisonStaircase
public import Directions.JamisonEscapeClassification

/-!
# Minimum field degree in the full lossless classification window

The endpoint is the proved lower bound on continuous rotation costs.
The general-position hypotheses below impose no size or symmetry
condition on a convex subset. The size threshold may depend on c.
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions

open BandGap Wiring.Sectors RimSpectrum Arithmetic Arithmetic.Stair Chord Chord.Four
variable {c : ℝ}

/-- The minimum field degree in the same window, attained on an ellipse. -/
theorem jamison_lossless_degree (ht : c < 69880/45961) :
    ∃ N : ℕ, ∀ n M : ℕ, N≤n → n≤M → (M:ℝ) ≤ c*n →
      ∃ h : ℕ, Allowed n M h ∧ (∀ t, Allowed n M t → h.totient≤t.totient) ∧
        2*(h.totient/2)=h.totient ∧
        IsLeast {d | HasBudget FrameCount n M d} (h.totient/2) ∧
        IsLeast {d | HasBudget FieldCount n M d} (h.totient/2) ∧
        IsLeast {d | HasBudget EllipseCount n M d} (h.totient/2) := by
  obtain ⟨N,H⟩ := redFrame ht
  refine ⟨max N 2000,?_⟩
  intro n M hn hM hm
  have hb := H n M (by omega) hm
  have hq : M+7≤2*n := by
    have hu : (M:ℝ)≤8/5*n := hm.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hf : 5*M≤8*n := by exact_mod_cast (show (5:ℝ)*M≤8*n by linarith)
    omega
  obtain ⟨hl,h,hw,he,hm'⟩ := solve inclFrame hb (by omega) hM hq
  rw [show least FrameCount n M = h.totient/2 by omega] at hl
  have hW := (hw.attain (by omega) hq).1
  exact ⟨h,hw,hm',by omega,hl,⟨hW.field,fun _ hs => hl.2 (HasBudget.frame hs)⟩,
    ⟨hW,fun _ hs => hl.2 (HasBudget.field hs).frame⟩⟩

end Directions
