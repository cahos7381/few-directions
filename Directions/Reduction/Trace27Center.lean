module

public import Directions.Reduction.Trace27LogLimit

/-!
# A central trace from radial and potential data, without energy hypotheses
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {ρ : Measure (ℝ × ℝ)} {ν Λ : Measure ℝ} {s k l R : ℝ}

/-- Logarithmic energy of a vector after a real two-by-two coordinate change.
Only differences are compared, so the factor 1/2 is omitted. -/
def logMatrixSq (a b c d : ℝ) (p : ℝ × ℝ) :=
  Real.log ((a*p.1 + b*p.2)^2 + (c*p.1 + d*p.2)^2)

def MatrixMinimum (ρ : Measure (ℝ × ℝ)) : Prop :=
  ∀ a b c d : ℝ, a*d-b*c ≠ 0 → ∀ z : ℝ × ℝ,
    0 ≤ ∫ p, logMatrixSq a b c d (p-z) - logMatrixSq a b c d p ∂ρ

theorem MatrixMinimum.scaled (hm : MatrixMinimum ρ) (s : ℝ) : ScaledMinimum ρ s := by
  intro a h hh
  have he (p : ℝ × ℝ) :
      logMatrixSq (-s) 1 h 0 (p-(a,s*a)) = logDistanceSq s a h p := by
    simp only [logMatrixSq,logDistanceSq,Prod.fst_sub,Prod.snd_sub,intercept]
    congr 1
    ring
  have he' (p : ℝ × ℝ) : logMatrixSq (-s) 1 h 0 p = logDistanceSq s 0 h p := by
    unfold logMatrixSq logDistanceSq intercept
    congr 1
    ring
  have ht := hm (-s) 1 h 0 (by linarith) (a,s*a)
  simp_rw [he,he'] at ht
  exact ht

theorem central_trace [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsProbabilityMeasure ν]
    (hw : PlaneScreen ρ Λ) (hv : ObservationBound ρ Λ) (hl : DensityAt Λ s l)
    (h₀ : NoCenterLines ρ) (ht : RayData ρ s k ν) (hz : ν {0} = 0) (hk : 0 < k)
    (hp : HorizontalBound ρ R) (hm : ScaledMinimum ρ s) :
    IsFiniteMeasure (radial k ν) ∧ NullSingletonClass (radial k ν) ∧
      InBox (radial k ν) R ∧ OrdinarySlice ρ s 0 (radial k ν) ∧
      MinAtZero (radial k ν) ∧ radius (radial k ν) = k ∧
      Integrable (fun x : ℝ => |x|⁻¹) ν := by
  obtain ⟨hi,hs⟩ := ray_trace hv hw hl h₀ ht hz hk
  have hf : IsFiniteMeasure (radial k ν) := radial_finite hi
  have hn := scaled_minimum_median h₀ hs hp hm
  exact ⟨hf,ordinary_no_atom hw hl hs (radial_zero hz) (radial_nonzero hz hk) hn,
    ordinary_box hs hp,hs,hn,radial_radius hz hk.le,hi⟩

theorem polar_contradiction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → Measure ℝ}
    [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsProbabilityMeasure ν]
    {C M : ℝ} {S : Set (Measure ℝ)}
    (hs : TestedBox S R C) (hw : PlaneScreen ρ Λ) (ho : OrdinaryFamily ρ Λ M S)
    (h : CutAverages P Z (radial k ν)) (hr : OrdinaryRows P Z S l)
    (hv : ObservationBound ρ Λ) (hl : DensityAt Λ s l)
    (h₀ : NoCenterLines ρ) (ht : RayData ρ s k ν) (hz : ν {0} = 0) (hk : 0 < k)
    (hp : HorizontalBound ρ R) (hm : ScaledMinimum ρ s) (he : l ≤ 3 / 2 * k) :
    False := by
  obtain ⟨hf,hn,_,_,hm',hr',_⟩ := central_trace hw hv hl h₀ ht hz hk hp hm
  exact plane_contradiction hs hw ho h hr (by rwa [hr']) hm' (by rwa [hr'])

end Trace
end Directions
