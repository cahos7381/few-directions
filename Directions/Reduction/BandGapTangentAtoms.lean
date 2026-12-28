module

public import Directions.Reduction.BandGapTangentPower

/-!
# Measurability of a kernel's atoms above a fixed threshold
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

open TopologicalSpace

variable {κ : (ℂ × ℂ) → Measure ℂ} {ν : Measure (ℂ × ℂ)} {θ : ENNReal}

/-- Data recorded by a single observer. -/
def viewData (e : ℂ × ℂ) := (e.1, code (e.2-e.1))

theorem view_measurable : Measurable viewData :=
  measurable_fst.prodMk (code_measurable.comp (measurable_snd.sub measurable_fst))

/-- The set of atoms of mass at least θ, with the conditioning variables retained. -/
def heavyAtoms (κ : (ℂ × ℂ) → Measure ℂ) (θ : ENNReal) : Set ((ℂ × ℂ) × ℂ) :=
  {u | θ ≤ κ u.1 {u.2}}

theorem atoms_measurable (hκ : Measurable κ) (hfin : ∀ v, IsFiniteMeasure (κ v))
    (θ : ENNReal) : MeasurableSet (heavyAtoms κ θ) := by
  let H (b : Set ℂ) := {u : (ℂ × ℂ) × ℂ | u.2 ∈ b}ᶜ ∪
    {u : (ℂ × ℂ) × ℂ | θ ≤ κ u.1 b}
  have he : heavyAtoms κ θ = ⋂ b ∈ countableBasis ℂ, H b := by
    ext u
    rw [Set.mem_iInter₂]
    constructor
    · intro h b _
      by_cases hb : u.2 ∈ b
      · exact .inr (le_trans h (measure_mono (Set.singleton_subset_iff.mpr hb)))
      exact .inl hb
    intro h
    change θ ≤ κ u.1 {u.2}
    by_contra! ht
    have := hfin u.1
    obtain ⟨U,hU,ho,hu⟩ := Measure.OuterRegular.outerRegular
      (measurableSet_singleton u.2) θ ht
    obtain ⟨b,hb,hx,hs⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp
      (ho.mem_nhds (hU (Set.mem_singleton _)))
    exact (lt_irrefl θ) (lt_of_le_of_lt ((h b hb).resolve_left (fun h' => h' hx))
      ((measure_mono hs).trans_lt hu))
  rw [he]
  refine MeasurableSet.biInter (countable_countableBasis ℂ) fun b hb => ?_
  have hm := ((isBasis_countableBasis ℂ).isOpen hb).measurableSet
  exact (measurable_snd hm).compl.union
    (measurableSet_le measurable_const ((Measure.measurable_coe hm).comp (hκ.comp measurable_fst)))

theorem ae_off_diagonal [NullSingletonClass μ] :
    ∀ᵐ e ∂μ.prod μ, e.1 ≠ e.2 := by
  refine (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).mpr ?_
  exact Eventually.of_forall fun p => (μ.ae_ne p).mono fun _ h => h.symm

end BandGap

end Directions
