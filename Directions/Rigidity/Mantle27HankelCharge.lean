module

public import Directions.Rigidity.Mantle27HankelCut

/-!
# The charged pencil and the two-sided angular cut
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s h L B : ℝ} {p q z w : ℂ}
variable {A D f g : ℂ → ℝ} {b : ℝ} {F : ℂ → ℂ} {r : ℕ → ℂ → ℝ}
variable {U V : Set ℝ} {T : ℝ} {χ : Measure ℝ} [IsFiniteMeasure χ]

variable {S T' : Set ℂ}

def pencilCharge (μ : Measure ℂ) (σ : Measure ℝ) (b : ℝ) (S T : Set ℂ) :=
  Real.toNNReal b • σ + sameCharge μ S T

instance : IsFiniteMeasure (pencilCharge μ σ b S T') := by unfold pencilCharge; infer_instance

theorem boxData_weighted {a c : ℝ} (hσ : BoxData σ s a)
    (hχ : BoxData χ s c) (hb : 0 ≤ b) :
    BoxData (Real.toNNReal b • σ + χ) s (b*a+c) := by
  apply BoxData.of_limit
  apply ((hσ.limit.const_mul b).add hχ.limit).congr'
  refine Eventually.of_forall fun x => ?_
  dsimp only [boxMean]
  rw [measureReal_add_apply,measureReal_def (μ := Real.toNNReal b • σ),
    Measure.coe_nnreal_smul_apply,ENNReal.toReal_mul,ENNReal.coe_toReal,
    Real.coe_toNNReal _ hb,← measureReal_def]
  ring

theorem AngularData.charge {C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ}
    (h : AngularData μ s C 𝒜 R) (hs : BoxData σ s L) (hb : 0 ≤ b)
    (hS : MeasurableSet S) (hT : MeasurableSet T') :
    BoxData (pencilCharge μ σ b S T') s
      (b*L + (1/2)*(rowPair μ C R (mark S) (mark S)+rowPair μ C R (mark T') (mark T'))) :=
  boxData_weighted hs (h.same hS hT) hb

/-- The exceptional set can be intersected over any countable family of pencils.
The same angular form can be fixed afterwards. -/
theorem pencil_charged_cut (hp : PointLaw μ B)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ)
    (hS : MeasurableSet S) (hT : MeasurableSet T') (hd : Fraction μ D)
    (hb : ∃ f, Capped μ (mark (S ∪ T')) b f)
    (hf : Continuous F) (hq : Quiet F B V)
    (hu : IsOpen U) (hc : IsCompact V) (ht : 0 < T)
    (hmarg : ∀ x ∈ U, Metric.closedBall x T ⊆ V)
    (hh : ∀ x ∈ U, ∀ t ∈ Ioo (0:ℝ) T,
      Pencil (chargedValue μ (mark (S ∪ T')) D b F (pencilCharge μ σ b S T')) x t) :
    ∀ᵐ s : ℝ, s ∈ U → ∀ C 𝒜 R, AngularData μ s C 𝒜 R →
      RealCut μ (mark (S ∪ T')) D b F s (rowPair μ C R)
        (b*(σ.rnDeriv volume s).toReal +
          (1/2)*(rowPair μ C R (mark S) (mark S)+rowPair μ C R (mark T') (mark T'))) := by
  have hb₀ : 0 ≤ b := by
    obtain ⟨f,h⟩ := hb
    rw [← h.mass]
    exact integral_nonneg_of_ae h.fraction.nonneg
  have hh' := pencil_realCut hp hv (fraction_mark (hS.union hT)) hd hb hf hq hu hc ht hmarg hh
  filter_upwards [hh',boxData_ae σ,boxData_ae (pencilCharge μ σ b S T')]
    with s hs hσ hχ hx C 𝒜 R hR
  rw [← tendsto_nhds_unique hχ.limit (hR.charge hσ hb₀ hS hT).limit]
  exact hs hx C 𝒜 R hR

end Directions.Mantle
