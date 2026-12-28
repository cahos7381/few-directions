module

public import Directions.Rigidity.BandGapBalanceSigned

/-!
# A linear lower density rules out uniformly superpolynomial decay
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

variable {x y z a b : ℝ} {m g : ℝ → ℝ}

variable {l h d e : ℝ} {A B : Bool → ℝ → ℝ}


def LinearFloor (m : ℝ → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), c * r ≤ m r

theorem floor_positive (hf : LinearFloor m) : PositiveNear m := by
  obtain ⟨c,hc,h⟩ := hf
  filter_upwards [h,self_mem_nhdsWithin] with r hr hr'
  exact (mul_pos hc (show 0 < r from hr')).trans_le hr

/-- A positive lower density prevents uniform decay faster than every power. -/
theorem floor_no_decay (hf : LinearFloor m) (hh : 1 ≤ h)
    (hu : ∀ᶠ r in 𝓝[>] (0:ℝ), (2*h)*m r ≤ m (h*r)) : False := by
  obtain ⟨c,hc,hl⟩ := hf
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl.and hu)
  let S := (fun r => m r/r) '' Set.Ioo 0 δ
  have hn : S.Nonempty := (Set.nonempty_Ioo.mpr hδ).image _
  have hc' : ∀ a ∈ S, c ≤ a := by
    rintro _ ⟨r,hr,rfl⟩
    exact (le_div_iff₀ hr.1).mpr (he hr).1
  have hp := le_csInf hn hc'
  have hb : BddBelow S := ⟨c,hc'⟩
  have he' : 2 * sInf S ≤ sInf S := by
    refine le_csInf hn ?_
    rintro _ ⟨r,hr,rfl⟩
    have hpos : 0 < h := by linarith
    have ha : r / h ∈ Set.Ioo 0 δ :=
      ⟨div_pos hr.1 hpos, lt_of_le_of_lt (div_le_self hr.1.le hh) hr.2⟩
    have hs : sInf S ≤ m (r/h) / (r/h) := csInf_le hb ⟨_,ha,rfl⟩
    have hu' := (he ha).2
    rw [mul_div_cancel₀ _ hpos.ne'] at hu'
    apply (le_div_iff₀ hr.1).mpr
    exact le_trans (by
      have hl' := mul_le_mul_of_nonneg_right ((le_div_iff₀ ha.1).mp hs)
        (show 0 ≤ 2*h by positivity)
      rw [show sInf S * (r/h) * (2*h) = 2 * sInf S * r by field_simp, mul_comm (m _)] at hl'
      exact hl') hu'
  linarith

end BandGap

end Directions
