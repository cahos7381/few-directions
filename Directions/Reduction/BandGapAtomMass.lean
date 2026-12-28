module

public import Directions.Reduction.BandGapAtomFinite

/-!
# A finite subset of the atoms captures nearly the entire measure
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

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

theorem finite_atom_mass (ha : ∀ᵐ z ∂μ, z ∈ atoms μ) {c : ℝ} (hc : c < 1) :
    ∃ V : Finset ℂ, (↑V : Set ℂ) ⊆ atoms μ ∧ c < μ.real V := by
  have hne : (atoms μ).Nonempty := ha.exists
  obtain ⟨x,hx⟩ := (countable_atoms μ).exists_eq_range hne
  let F (n : ℕ) : Finset ℂ := (range n).image x
  let A (n : ℕ) := (↑(F n) : Set ℂ)
  have hmono : Monotone A := fun a b h => image_mono x (range_mono h)
  have he : (⋃ n, A n) = atoms μ := by
    rw [hx]
    ext z
    constructor
    · intro hz
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact ⟨i,rfl⟩
    rintro ⟨i,rfl⟩
    exact Set.mem_iUnion.mpr ⟨i+1,mem_image_of_mem x (mem_range.mpr (Nat.lt_succ_self i))⟩
  have hm : μ (atoms μ) = 1 := by
    have hh : (atoms μ) =ᵐ[μ] Set.univ := by
      filter_upwards [ha] with p hp
      exact ⟨fun _ => Set.mem_univ _, fun _ => hp⟩
    rw [measure_congr hh, measure_univ]
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [he,hm] at ht
  have hu := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  rw [ENNReal.toReal_one] at hu
  obtain ⟨n,hn⟩ := (hu.eventually_const_lt hc).exists
  exact ⟨F n,(Set.subset_iUnion A n).trans_eq he,hn⟩

theorem parcel_mass (μ : Measure ℂ) [IsProbabilityMeasure μ] (V : Finset ℂ) :
    μ.real V = ∑ p ∈ V, μ.real {p} := by
  simp

end BandGap

end Directions
