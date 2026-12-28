module

public import Directions.Reduction.BandGapTangentIsolated

/-!
# Exact returns to a line through a typical pair of points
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

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

def SameView (e f : ℂ × ℂ) : Prop :=
  e.1 = f.1 ∧ code (e.2-e.1) = code (f.2-f.1)

/-- Return to the same observation value, with a distinct target arbitrarily close. -/
def Recurrent (K : Set (ℂ × ℂ)) (e : ℂ × ℂ) : Prop :=
  ∀ n : ℕ, ∃ f ∈ K, SameView e f ∧ f.2 ≠ e.2 ∧ ‖f.2-e.2‖ ≤ grain n

theorem recurrent_ae (hn : NoReconstruction μ) (hk : IsCompact K) :
    ∀ᵐ e ∂μ.prod μ, e ∈ K → e.1 ≠ e.2 → Recurrent K e := by
  have hnone : ∀ᵐ e ∂μ.prod μ, ∀ n : ℕ, e ∉ isolated K (grain n) := by
    refine ae_all_iff.mpr fun n => ?_
    rw [ae_iff]
    simpa using isolated_null hn hk (grain_range n).1
  filter_upwards [hnone] with e he
  intro hmem hne n
  have hx : e ∈ ⋃ k, mates K (grain n) (grain k) := by
    by_contra h
    exact he n ⟨⟨hmem,hne⟩,h⟩
  obtain ⟨k,hk'⟩ := Set.mem_iUnion.mp hx
  obtain ⟨_,f,hf,hline,h₁,h₂,h₃⟩ := mem_mates.mp hk'
  have hfn := (sub_ne_zero.mp (norm_pos_iff.mp ((grain_range k).1.trans_le h₁))).symm
  have hdiff := sub_ne_zero.mp (norm_pos_iff.mp ((grain_range k).1.trans_le h₂))
  exact ⟨f,hf,(commonLine_code hne hfn).mp hline,hdiff,h₃⟩

theorem same_code_transfer {x y z : ℂ} (hne : z ≠ y)
    (h : code (y-x) = code (z-x)) : code (z-y) = code (y-x) := by
  have hn : conj (z-y) ≠ 0 := by simpa only [map_ne_zero] using sub_ne_zero.mpr hne
  apply mul_right_cancel₀ hn
  rw [code_cancel, show z-y = (z-x) - (y-x) by ring, map_sub, mul_sub]
  rw [code_cancel, h, code_cancel]

theorem recurrent_secant {S : Set ℂ} {p q : ℂ}
    (h : Recurrent (S ×ˢ S) (q,p)) : SecantLimit S p (code (q-p)) := by
  choose f hf hv hne hd using h
  refine ⟨fun n => (f n).2, fun n => (hf n).2, hne, ?_, ?_⟩
  · refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) grain_limit)
    rw [dist_eq_norm]
    exact hd n
  refine Tendsto.congr' (Eventually.of_forall fun n => ?_) tendsto_const_nhds
  have h₁ : q = (f n).1 := (hv n).1
  have h₂ : code (p-q) = code ((f n).2-(f n).1) := (hv n).2
  rw [← h₁] at h₂
  exact (code_sub_swap q p).trans (same_code_transfer (hne n) h₂).symm

end BandGap

end Directions
