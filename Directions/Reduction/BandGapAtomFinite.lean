module

public import Directions.Reduction.BandGapAtomRays

/-!
# One atom forces the entire limiting law to be purely atomic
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

variable {x : ℂ}

theorem finite_rays (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hg : ∀ i, General (P i))
    (hm : ∀ᶠ i in atTop, (lines (P i)).card ≤ 2*(P i).card)
    (hx : x ∈ atoms μ) : (rays (live μ) x).Finite := by
  by_contra h
  have hpos : 0 < μ.real {x} :=
    lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff (measure_lt_top _ _).ne).mpr
      (show 0 < μ {x} from hx).ne').symm
  have ht : 0 < 9/10 * μ.real {x} := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (9/10 * μ.real {x}))
  obtain ⟨T,hT,he⟩ := Set.Infinite.exists_subset_card_eq h n
  obtain ⟨V,hv,hsub,hcodes⟩ := witness_sites (atom_live hx) hT
  obtain ⟨r,δ,hr,hr',hd,hs,hs',hf⟩ := common_scale V
  obtain ⟨i,hi,hlim⟩ := (hm.and (parcel_eventually hl hp hsub hr hr')).exists
  have hcount := (parcel_fans (hg i) hr hs hd hs' hf
    (fun z hz => (hlim z hz).1) hv hcodes).trans hi
  rw [he] at hcount
  have hcount' : (n:ℝ) * (parcel (P i) r x).card ≤ 2 * (P i).card := by exact_mod_cast hcount
  have hi' : (0:ℝ) < (P i).card := by exact_mod_cast card_pos.mpr (hp i)
  have h₁ := mul_lt_mul_of_pos_right ((div_lt_iff₀ ht).mp hn) hi'
  have h₂ := mul_le_mul_of_nonneg_left (hlim x hv).2.le (Nat.cast_nonneg n)
  linarith

theorem supported_on_atoms (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) (hg : ∀ i, General (P i))
    (hm : ∀ᶠ i in atTop, (lines (P i)).card ≤ 2*(P i).card)
    (ho : LocalGraph μ) (hx : x ∈ atoms μ) : ∀ᵐ z ∂μ, z ∈ atoms μ := by
  let D := rays (live μ) x
  have hD := finite_rays hl hp hg hm hx
  have hnull : μ (⋃ d ∈ D, rayLine x d \ atoms μ) = 0 :=
    (measure_biUnion_null_iff hD.countable).mpr fun d _ => line_diffuse_null hl hp hn ho x d
  have hz : ∀ᵐ z ∂μ, z ∉ (⋃ d ∈ D, rayLine x d \ atoms μ) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [live_ae μ,hz] with z hv h
  by_contra hb
  have hne : z ≠ x := fun he => hb (he.symm ▸ hx)
  have hd : code (x-z) ∈ D := ⟨z,hv,hne.symm,rfl⟩
  exact h (Set.mem_iUnion₂.mpr ⟨_,hd,(rayLine_code hne).mpr (code_sub_swap _ _),hb⟩)

end BandGap

end Directions
