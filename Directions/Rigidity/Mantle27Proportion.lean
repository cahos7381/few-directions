module

public import Directions.Rigidity.Mantle27AllMasks

/-!
# The proportion-constrained cut for almost every ordinary slope
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L B H K ε r : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {R : ℝ} {p : Polynomial ℝ} {ν ω : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ω]
variable {P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ}
variable {σ : Measure ℝ} [IsFiniteMeasure σ] {M a : ℝ} {U V : Set ℝ}

def DensePencils (μ : Measure ℂ) (σ : Measure ℝ) (H R : ℝ) (U : Set ℝ) (a : ℝ) : Prop :=
  ∃ 𝒜 : Set (Set ℂ), 𝒜.Countable ∧ μ.MeasureDense 𝒜 ∧
    ∀ (q : ℚ), (q : ℝ) ∈ Ioo (0:ℝ) 1 →
      ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, ∀ C ∈ 𝒜,
        MaskPencil μ σ (X \ C) ((Y \ X) \ C) Cᶜ q H R U a

def OrdinaryCuts (μ : Measure ℂ) (σ : Measure ℝ) (U : Set ℝ) : Prop :=
  ∀ᵐ s : ℝ, s ∈ U → ∀ C 𝒜 W, AngularData μ s C 𝒜 W →
    IgnoresNull s (rowPair μ C W) →
      ∀ (q : ℚ), (q : ℝ) ∈ Ioo (0:ℝ) 1 →
        ∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T →
          ProportionalCut μ s (rowPair μ C W) (σ.rnDeriv volume s).toReal q S T

/-- All choices after the real slope, even arbitrary disjoint Borel masks,
are supported by one fixed countable set of determinant tests. -/
theorem ordinary_cuts (hp : PointLaw μ B) (hm : PlaneLogBound μ M)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hc : ChartDomain B K H R a U V)
    (ht : DensePencils μ σ H R U a) : OrdinaryCuts μ σ U := by
  obtain ⟨𝒜,ha,hd,h⟩ := ht
  have hh : ∀ᵐ s : ℝ, ∀ q : ℚ, (q : ℝ) ∈ Ioo (0:ℝ) 1 →
      ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, ∀ C ∈ 𝒜, s ∈ U →
        ∀ c ℬ W, AngularData μ s c ℬ W →
          RetainedCut μ s (rowPair μ c W) (σ.rnDeriv volume s).toReal q
            (X \ C) ((Y \ X) \ C) Cᶜ := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : (q : ℝ) ∈ Ioo (0:ℝ) 1
    · apply Eventually.mono _ (fun _ h' _ => h')
      apply (ae_ball_iff ha).mpr
      intro X hX
      apply (ae_ball_iff ha).mpr
      intro Y hY
      apply (ae_ball_iff ha).mpr
      intro C hC
      have hx := hd.measurable _ hX
      have hy := hd.measurable _ hY
      have hz := hd.measurable _ hC
      have hs : (X \ C) ∪ ((Y \ X) \ C) ⊆ Cᶜ :=
        union_subset (fun _ hu => hu.2) (fun _ hu => hu.2)
      exact (h q hq X hX Y hY C hC).retained hp hm hv
        (hx.diff hz) ((hy.diff hx).diff hz) hz.compl hs (Ioo_subset_Icc_self hq) hc
    exact Eventually.of_forall fun _ h' => (hq h').elim
  filter_upwards [hh,boxData_ae σ] with s hs hσ hu c ℬ W hw hz q hq S T hS hT hj
  have hP := hw.form hv hσ
  have hr := Ioo_subset_Icc_self hq
  refine proportional_of_dense hd hP hr ?_ hS hT hj
  intro X hX Y hY
  have hx := hd.measurable _ hX
  exact proportional_of_retained hd hP hz hx ((hd.measurable _ hY).diff hx) hr
    (fun C hC => hs q hq X hX Y hY C hC hu c ℬ W hw)

end Directions.Mantle
