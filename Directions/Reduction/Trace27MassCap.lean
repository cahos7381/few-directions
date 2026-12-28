module

public import Directions.Reduction.Trace27Pair

/-!
# Uniform total mass from two separated positive half-lines
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {γ : Measure ℝ} {L C R : ℝ} {p : CutPair} {S : Set (Measure ℝ)}

theorem cap_of_rational [IsFiniteMeasure γ] (hb : InBox γ R)
    (h : RationalTests L γ) : ∀ᵐ x ∂γ, value γ x ≤ L := by
  filter_upwards [rational_support γ] with x hx
  by_contra! hbad
  let δ := (value γ x - L) / (3 * mass γ + 1)
  have hm := mass_pos γ
  have hd : 0 < δ := div_pos (sub_pos.mpr hbad) (by positivity)
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show x - δ < x by linarith)
  obtain ⟨b, hb', hb''⟩ := exists_rat_btwn (show x < x + δ by linarith)
  have hr : ∀ᵐ z ∂γ.restrict (Ioc (a : ℝ) b), |x - z| ≤ δ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [abs_sub_le_iff]
    constructor <;> linarith only [ha, hb'', hz.1, hz.2]
  have hu : 0 < mass (γ.restrict (Ioc (a : ℝ) b)) := by
    apply lt_of_lt_of_le (hx a b ⟨ha', hb'⟩)
    simp only [mass, measureReal_restrict_apply_univ]
    exact measureReal_mono Ioo_subset_Ioc_self
  have hf := h a b 0 0 (by simp) (1 / 2) (by constructor <;> norm_num)
  simp only [Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Ioc_self,
    Measure.restrict_empty, show mass 0 = 0 by simp [mass], add_zero] at hf
  rw [div_mul_eq_mul_div, one_mul] at hf
  have hh := nearby_cap hb.coord hd.le Measure.restrict_le_self hu hr hf
  have he : δ * (3 * mass γ + 1) = value γ x - L := div_mul_cancel₀ _ (by positivity)
  linarith only [hd, he, hh]

theorem point_of_real_pos {s : Set ℝ} {P : ℝ → Prop}
    (hs : MeasurableSet s) (hm : 0 < γ.real s) (h : ∀ᵐ x ∂γ, P x) : ∃ x ∈ s, P x := by
  have : (ae (γ.restrict s)).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    intro hz
    exact hm.ne' (by rw [Measure.real, hz, ENNReal.toReal_zero])
  exact ((ae_restrict_mem hs).and (ae_restrict_of_ae h)).exists

theorem pair_mass_cap [IsFiniteMeasure γ] (hb : InBox γ R)
    (h : RationalTests L γ) (hl : L ≤ C) (hp : 0 < pairMass p γ) :
    mass γ * (hi p - lo p) ≤ 2*C := by
  have hc := cap_of_rational hb h
  obtain ⟨hx, hy⟩ := pairMass_pos hp
  obtain ⟨x, hx', hx''⟩ := point_of_real_pos measurableSet_Iic hx hc
  obtain ⟨y, hy', hy''⟩ := point_of_real_pos measurableSet_Ioi hy hc
  have h₁ := (abs_sub_le_iff.mp ((value_jensen hb.coord x).trans hx'')).2
  have h₂ := (abs_sub_le_iff.mp ((value_jensen hb.coord y).trans hy'')).1
  have h₃ : hi p - lo p ≤ y - x := sub_le_sub (le_of_lt hy') hx'
  linarith only [h₁, h₂, hl, mul_le_mul_of_nonneg_left h₃ (mass_pos γ)]

/-- A uniform support box and a uniform upper bound for the labels of all
ordinary slices. These slices can be atomic. -/
def TestedBox (S : Set (Measure ℝ)) (R C : ℝ) : Prop :=
  ∀ μ ∈ S, IsFiniteMeasure μ ∧ InBox μ R ∧ ∃ L ≤ C, RationalTests L μ

def pairBound (C : ℝ) (p : CutPair) := 1 + |2*C / (hi p - lo p)|

theorem pairBound_pos (C : ℝ) (p : CutPair) : 0 < pairBound C p :=
  add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)

theorem TestedBox.mass_le (hs : TestedBox S R C) (hg : γ ∈ S) (hp : 0 < pairMass p γ) :
    mass γ ≤ pairBound C p := by
  obtain ⟨hf, hb, L, hl, h⟩ := hs γ hg
  have he := (le_div_iff₀ (sub_pos.mpr (cut_gap p))).mpr (pair_mass_cap hb h hl hp)
  exact he.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))

theorem TestedBox.pair_le (hs : TestedBox S R C) (hg : γ ∈ S) (p : CutPair) :
    pairMass p γ ≤ (pairBound C p)^2 := by
  by_cases hp : 0 < pairMass p γ
  · have := (hs γ hg).1
    have hm := hs.mass_le hg hp
    rw [sq]
    exact mul_le_mul ((leftMass_le p γ).trans hm) ((rightMass_le p γ).trans hm)
      (rightMass_nn _ _) (pairBound_pos _ _).le
  · exact (not_lt.mp hp).trans (sq_nonneg _)

end Trace
end Directions
