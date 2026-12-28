module

public import Directions.Classification.Escape28Cloud
public import Directions.Margin.Breeze28Setting

/-!
# Passing to an arbitrary good orientation without losing any angular mass bound
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology ENNReal

namespace Directions.BandGap.Escape28

open Wiring Wiring.Sectors Trace Trace.SampleScreen

variable {S Q : ℕ → Finset ℂ} {μ Λ Δ : Measure ℂ} {B c M : ℝ} {u : ℂ}

/-- The inputs still available on the retained cloud, at the original limiting ratio. -/
structure Adapted (Q : ℕ → Finset ℂ) (μ Λ : Measure ℂ) (M B c : ℝ) : Prop where
  positive : 0 < B
  nonempty : ∀ i, (Q i).Nonempty
  regular : ∀ i, Regular (Q i)
  bounded : ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ B
  sequence : Sequence Q
  probability : IsProbabilityMeasure μ
  limit : EmpiricalLimit Q μ
  diffuse : NullSingletonClass μ
  graph : NoReconstruction μ
  line : ∀ p d, μ (rayLine p d) = 0
  cloud : Frost.Cloud atTop Q Q μ M 1 B
  arc : ArcLimit Q Λ
  mass : Λ.real Set.univ ≤ c

theorem Limit.adapted (h : Limit S μ Δ B c) (hb : 0 < B) (hc : c < 2) :
    ∃ (φ : ℕ → ℕ) (G : ℕ → Finset ℂ) (Λ : Measure ℂ) (M : ℝ),
      StrictMono φ ∧ Trim S G ∧ Adapted (G ∘ φ) μ Λ M B c := by
  obtain ⟨G,M,ht,hd,hr,hn,hu⟩ := h.cloud hc
  obtain ⟨ψ,Λ,hψ,hl,hf,hm,ha⟩ := OpenAngle28.compact hd.size hu
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hd.size.eventually (eventually_gt_atTop 0))
  let σ := fun i : ℕ => k+i
  have hσ : StrictMono σ := fun i j hij => Nat.add_lt_add_left hij k
  let φ := ψ ∘ σ
  have hφ : StrictMono φ := hψ.comp hσ
  have hw : DirectionLimit (G ∘ φ) Λ := fun f hf => (hl f hf).comp hσ.tendsto_atTop
  have he := ht.empirical h.nonempty h.bounded h.limit
  have hQ : Sequence G := by
    refine ⟨hd.size,?_⟩
    filter_upwards [hn,hu (2-c) (by linarith)] with i hi hm
    rw [add_sub_cancel] at hm
    exact ⟨hr i,Nat.zero_le _,by exact_mod_cast hm,hi⟩
  have hh := hφ.tendsto_atTop
  refine ⟨φ,G,Λ,M,hφ,ht,hb,?_,fun i => hr (φ i),fun i p hp => h.bounded _ _ (ht.sub _ hp),
    ⟨hd.size.comp hh,hh.eventually hQ.sample⟩,h.probability,fun f hf => (he f hf).comp hh,
    h.diffuse,h.graph,h.line,⟨hd.pos,hd.exponent,hd.size.comp hh,hh.eventually hd.sub,
      hd.count.along hh,hh.eventually hd.bound,hd.compact,fun f hf => (hd.weak f hf).comp hh⟩,
    ⟨hf,ha,hm.trans_lt hc,hw⟩,hm⟩
  intro i
  exact card_pos.mp (hk _ ((Nat.le_add_right k i).trans (hψ.id_le _)))

theorem Adapted.rotate (h : Adapted Q μ Λ M B c) (hu : ‖u‖ = 1)
    (hs : ∀ i, ∀ d ∈ codes (Q i), u^2*d ≠ -1) (hn : ∀ᵐ d ∂Λ, u^2*d ≠ -1) :
    Adapted (Turn28.push u ∘ Q) (Turn28.spin u μ) (Turn28.spin (u^2) Λ) M B c ∧
      (∀ᵐ d ∂Turn28.spin (u^2) Λ, d ≠ -1) := by
  have := h.probability
  have := h.diffuse
  have := h.arc.finite
  obtain ⟨hf,ha,hm,hl,he⟩ := Turn28.transfer hu h.arc.unit le_rfl h.arc.weak hn
  have hr (i) := Turn28.regular hu (h.regular i).gen (hs i)
  refine ⟨⟨h.positive,?_,hr,fun i => Turn28.bounded hu (h.bounded i),
    ⟨Turn28.size hu h.sequence.size,?_⟩,Turn28.probability _,Turn28.empirical_limit hu h.limit,
    Turn28.diffuse hu,Turn28.graph hu h.graph,Turn28.line hu h.line,Turn28.cloud hu h.cloud,
    ⟨hf,ha,hm.trans_lt h.arc.mass,hl⟩,hm.trans h.mass⟩,he⟩
  · intro i
    rw [← card_pos,Function.comp_apply,Turn28.card hu]
    exact card_pos.mpr (h.nonempty i)
  filter_upwards [h.sequence.sample] with i hi
  refine ⟨hr i,Nat.zero_le _,?_,Turn28.nochief hu hi.thin⟩
  rw [Function.comp_apply,Turn28.lines_card hu,Turn28.card hu]
  exact hi.few

theorem Adapted.orient (h : Adapted Q μ Λ M B c) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      Adapted (Turn28.push u ∘ Q) (Turn28.spin u μ) (Turn28.spin (u^2) Λ) M B c ∧
      (∀ᵐ d ∂Turn28.spin (u^2) Λ, d ≠ -1) := by
  have := h.arc.finite
  obtain ⟨u,hu,hs,hn⟩ := Turn28.choose Q Λ
  exact ⟨u,hu,h.rotate hu hs hn⟩

end Directions.BandGap.Escape28
