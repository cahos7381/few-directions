module

public import Directions.Rigidity.BandGapSlopesLine

/-!
# No reconstruction implies atomless slope conditionals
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


theorem slope_pair_transfer (h : SlopeLaw μ γ κ) {P : ℂ × ℂ → Prop}
    (hm : MeasurableSet {e | P e}) (hp : ∀ᵐ e ∂μ.prod μ, P e) :
    ∀ᵐ u ∂μ.prod γ, ∀ᵐ q ∂κ u, P (u.1,q) :=
  (slope_transfer_ae h (P:=fun z => P (z.1.1,z.2))
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hm)).mp hp

theorem slope_pair_no_atom [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) :
    ∀ᵐ u ∂μ.prod γ, ∀ᵐ q ∂κ u, κ (u.1,slope u.1 q) {q} = 0 := by
  let K := fun w : ℂ × ℂ => κ (w.1,chart w.2)
  have hk : Measurable K := (slope_law_measurable h).comp
    (measurable_fst.prodMk (chart_measurable.comp measurable_snd))
  have hf : ∀ w, IsFiniteMeasure (K w) := fun _ => h.finite _
  have he (n : ℕ) : ∀ᵐ u ∂μ.prod γ, ∀ᵐ q ∂κ u,
      ¬ (n:ENNReal)⁻¹ ≤ κ (u.1,slope u.1 q) {q} := by
    have hm := (observation_measurable (atoms_measurable hk hf (n:ENNReal)⁻¹)).compl
    apply slope_pair_transfer h (P:=fun e => observation e ∉ heavyAtoms K (n:ENNReal)⁻¹) hm
    rw [ae_iff]
    simp only [not_not]
    exact no_heavy_atoms hn hk hf
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
  filter_upwards [ae_all_iff.mpr he] with u hu
  filter_upwards [ae_all_iff.mpr hu] with q hq
  by_contra hc
  obtain ⟨n,hh⟩ := ENNReal.exists_inv_nat_lt hc
  exact hq n hh.le

theorem slope_diffuse [IsProbabilityMeasure μ] [NullSingletonClass μ] (hd : XDiffuse μ)
    (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) :
    ∀ᵐ u ∂μ.prod γ, NullSingletonClass (κ u) := by
  filter_upwards [slope_pair_no_atom hn h,slope_on_line hd h] with u hu hl
  refine ⟨fun x => ?_⟩
  by_contra hx
  obtain ⟨q,hq,h₁,h₂⟩ := pick_of_ae (pos_iff_ne_zero.mpr hx) (hu.and hl)
  rw [h₂.2,show q = x from hq] at h₁
  exact hx h₁

end BandGap

end Directions
