module

public import Directions.Rigidity.BandGapSlopesTransfer

/-!
# The conditional targets lie on a nonvertical line through the observer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}

variable {κ : ℂ × ℝ → Measure ℂ}

variable {F M : ℝ → ℝ}

variable {S T : Set ℝ} {U : Set ℂ}

variable {B : Set ℂ}


theorem x_diffuse_of_ray_null (hn : ∀ p d : ℂ, μ (rayLine p d) = 0) :
    XDiffuse μ := by
  intro x
  refine measure_mono_null ?_ (hn (x:ℂ) (-1))
  intro z hz
  change z.re = x at hz
  change z - (x:ℂ) = -1 * conj (z - (x:ℂ))
  apply Complex.ext <;> simp [hz]

theorem slope_data_line_ae [IsFiniteMeasure μ] (hd : XDiffuse μ) :
    ∀ᵐ e ∂μ.prod μ, OnSlope e.1 (slope e.1 e.2) e.2 := by
  have hm : MeasurableSet {e : ℂ × ℂ | e.2.re ≠ e.1.re} :=
    (measurableSet_eq_fun (measurable_re.comp measurable_snd)
      (measurable_re.comp measurable_fst)).compl
  have he := (Measure.ae_prod_iff_ae_ae (μ:=μ) (ν:=μ) hm).mpr
    (Eventually.of_forall fun p => x_ne_ae hd p.re)
  exact he.mono fun _ hx => ⟨hx,rfl⟩

theorem slope_on_line [IsFiniteMeasure μ] (hd : XDiffuse μ) (h : SlopeLaw μ γ κ) :
    ∀ᵐ u ∂μ.prod γ, ∀ᵐ q ∂κ u, OnSlope u.1 u.2 q := by
  have hm : MeasurableSet {z : (ℂ × ℝ) × ℂ | OnSlope z.1.1 z.1.2 z.2} := by
    unfold OnSlope
    rw [Set.ofPred_and]
    exact (measurableSet_eq_fun (measurable_re.comp measurable_snd)
      (measurable_re.comp (measurable_fst.comp measurable_fst))).compl.inter
        (measurableSet_eq_fun (slope_joint_measurable.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
            (measurable_snd.comp measurable_fst))
  exact (slope_transfer_ae h hm).mp (slope_data_line_ae hd)

end BandGap

end Directions
