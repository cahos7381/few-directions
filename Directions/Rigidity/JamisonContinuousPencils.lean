module

public import Directions.Rigidity.Mantle27Universal
public import Directions.Rigidity.Mantle27Growth

/-!
# Continuity sets, compact growth and the global angular inequality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Set Mantle Frost Metric
open scoped Classical Topology

variable {ι : Type*} {l : Filter ι} [l.NeBot] {P A : ι → Finset ℂ}
  {μ : Measure ℂ} [IsFiniteMeasure μ] {C α B M : ℝ}
  {σ : Measure ℝ} [IsFiniteMeasure σ] {K H R a : ℝ} {U V : Set ℝ} {S : Set ℂ}

omit [l.NeBot] in
theorem jamison_cloud_filter (h : Cloud l P A μ C α B) (hs : ContinuityMask μ S) :
    Cloud l P (fun i => (A i).filter (· ∈ S)) (μ.restrict S) C α B :=
  cloud_filter h hs

theorem jamison_ordinary_global (h : Frost.Cloud l P P μ C α B) (hp : 0 < B)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ)
    (ht : ∀ K : ℝ, 0 < K → ∃ H R : ℝ, B*K+B < H ∧ H < R ∧
      ContinuousPencils μ σ H R (Ioo (-(K-1)) (K-1)) 1) :
    OrdinaryCuts μ σ univ :=
  cloud_ordinary_global h hp hv ht

theorem jamison_charged_growth {A D : ℂ → ℝ} {b : ℝ} {F : ℂ → ℂ} {U : Set ℂ} (hp : PointLaw μ B) (ha : Fraction μ A) (hd : Fraction μ D)
    (hb : ∃ f, Capped μ A b f) (hf : Continuous F)
    (χ : Measure ℝ) [IsFiniteMeasure χ] (hu : IsCompact U) :
    ∃ C : ℝ, ∀ z ∈ U, z.im ≠ 0 → |chargedValue μ A D b F χ z| ≤ C * light z :=
  charged_compact_growth hp ha hd hb hf χ hu

end Directions
