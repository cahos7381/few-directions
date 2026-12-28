module

public import Directions.Reduction.Trace27Away

/-!
# Finiteness at the puncture from uniform thin-core bounds
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {γ : Measure ℝ} {s b ε : ℝ} {X Y : Set ℝ}

def centralIoc (t : PositiveRat) := Ioc (-(t.val:ℝ)) (t.val:ℝ)

theorem central_horizon (t : PositiveRat) : Horizon (centralIoc t) :=
  Or.inr (Or.inl ⟨-t.val,t.val,by simp [centralIoc]⟩)

theorem band_mono {h : ℝ} (hxy : X ⊆ Y) : band s b h X ⊆ band s b h Y :=
  fun _ hp => ⟨hxy hp.1,hp.2⟩

theorem bandMass_mono [IsFiniteMeasure ρ] {h : ℝ} (hh : 0 < h) (hxy : X ⊆ Y) :
    bandMass ρ s b X h ≤ bandMass ρ s b Y h :=
  div_le_div_of_nonneg_right (measureReal_mono (band_mono hxy)) (by positivity)

theorem tails_directed (X : Set ℝ) :
    Directed (fun a b => a ⊆ b) (fun t => X ∩ tailMinus t) ∧
    Directed (fun a b => a ⊆ b) (fun t => X ∩ tailPlus t) := by
  have hh : ∀ i j : PositiveRat, ∃ t : PositiveRat,
      (t.val:ℝ) ≤ i.val ∧ (t.val:ℝ) ≤ j.val := by
    intro i j
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (lt_min i.property j.property)
    exact ⟨⟨t,ht⟩,(lt_min_iff.mp ht').1.le,(lt_min_iff.mp ht').2.le⟩
  constructor
  · intro i j
    obtain ⟨t,h₁,h₂⟩ := hh i j
    exact ⟨t,inter_subset_inter_right _ (Iic_subset_Iic.mpr (neg_le_neg h₁)),
      inter_subset_inter_right _ (Iic_subset_Iic.mpr (neg_le_neg h₂))⟩
  · intro i j
    obtain ⟨t,h₁,h₂⟩ := hh i j
    exact ⟨t,inter_subset_inter_right _ (Ioi_subset_Ioi h₁),
      inter_subset_inter_right _ (Ioi_subset_Ioi h₂)⟩

theorem AwayTrace.core_bound [IsFiniteMeasure ρ] (ha : AwayTrace ρ s b γ)
    (hz : γ {0} = 0) (t : PositiveRat)
    (hh : ∀ᶠ h : ℝ in 𝓝[>] 0, bandMass ρ s b (centralIoc t) h ≤ ε) :
    γ (centralIoc t) ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by
  let X := centralIoc t
  have him (Y : Set ℝ) (hy : Horizon Y) (hs : Y ⊆ X)
      (hg : ∃ u : ℝ, 0 < u ∧ ∀ x ∈ Y, u ≤ |x|) : γ Y ≤ ENNReal.ofReal ε := by
    obtain ⟨hf,hd⟩ := ha Y hy hg
    have hu : γ.real Y ≤ ε := by
      apply le_of_tendsto (bandMass_limit hd)
      filter_upwards [hh,eventually_mem_nhdsWithin] with h hb hp
      exact (bandMass_mono hp hs).trans hb
    have ht := ENNReal.ofReal_le_ofReal hu
    rwa [Measure.real,ENNReal.ofReal_toReal hf.ne] at ht
  have he : X ⊆ ((⋃ r,X ∩ tailMinus r) ∪ (⋃ r,X ∩ tailPlus r)) ∪ {0} := by
    intro x hx
    by_cases h : x = 0
    · exact Or.inr h
    rcases tail_cover (show x ∈ ({0}:Set ℝ)ᶜ from h) with hm|hp
    · obtain ⟨r,hr⟩ := mem_iUnion.mp hm
      exact Or.inl (Or.inl (mem_iUnion.mpr ⟨r,hx,hr⟩))
    · obtain ⟨r,hr⟩ := mem_iUnion.mp hp
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨r,hx,hr⟩))
  apply (measure_mono he).trans ((measure_union_le _ _).trans _)
  rw [hz,add_zero]
  apply (measure_union_le _ _).trans
  rw [(tails_directed X).1.measure_iUnion, (tails_directed X).2.measure_iUnion]
  apply add_le_add
  · exact iSup_le fun r => him _ (horizon_inter_minus (central_horizon t) r)
      inter_subset_left (away_minus r inter_subset_right)
  · exact iSup_le fun r => him _ (horizon_inter_plus (central_horizon t) r)
      inter_subset_left (away_plus r inter_subset_right)

theorem AwayTrace.finite [IsFiniteMeasure ρ] (ha : AwayTrace ρ s b γ)
    (hz : γ {0} = 0) (hc : ThinCore ρ s b) : IsFiniteMeasure γ := by
  obtain ⟨u,hu,hh⟩ := hc 1 one_pos
  let t : PositiveRat := ⟨u,hu⟩
  have h₁ := (ha _ (horizon_minus t) (away_minus t Subset.rfl)).1
  have h₂ := (ha _ (horizon_plus t) (away_plus t Subset.rfl)).1
  have h₃ : γ (centralIoc t) < ⊤ := (ha.core_bound hz t hh).trans_lt (by finiteness)
  have he : univ ⊆ (tailMinus t ∪ tailPlus t) ∪ centralIoc t := by
    intro x hx
    rcases le_or_gt x (-↑u) with he|he
    · exact Or.inl (Or.inl he)
    rcases le_or_gt x (u:ℝ) with h|h
    · exact Or.inr ⟨he,h⟩
    · exact Or.inl (Or.inr h)
  exact ⟨(measure_mono he).trans_lt (measure_union_lt_top (measure_union_lt_top h₁ h₂) h₃)⟩

end Trace
end Directions
