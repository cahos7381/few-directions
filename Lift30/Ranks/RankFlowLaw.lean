/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowDrift
public import Lift30.Ranks.RankOrbit
public import Lift30.Flows.LawFactors

/-!
# The signed speed law of an injective stationary flow
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Flow

open Average

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Flow Ω}

theorem Stationary.speed_law (h : F.Stationary μ)
    (hi : ∀ᵐ ω ∂μ, Injective (F.speed ω)) :
    ∀ᵐ ω ∂μ, Law (fun i => -F.speed ω i) := by
  let K := Set.Icc (-1:ℝ) 1
  let : Nonempty K := ⟨⟨0,by norm_num [K]⟩⟩
  let f : Ω → K := fun ω => ⟨F.speed ω 0,abs_le.mp (F.speed_bound ω 0)⟩
  let g : K → ℝ := fun x => -(x:ℝ)
  have hf : Measurable f := (h.measurable_speed 0).subtype_mk
  have hg : Continuous g := continuous_subtypeVal.neg
  have hinj : Injective g := fun _ _ he => Subtype.ext (neg_injective he)
  have he (ω : Ω) (i : ℤ) : g (f (F.space.move i ω)) = -F.speed ω i := by
    simp only [f,g,F.speed_spatial,zero_add]
  have hd : ∀ᵐ ω ∂μ, Injective (fun n : ℕ => f (F.space.pos^[n] ω)) := by
    filter_upwards [hi] with ω hw i j hij
    have hh := congrArg g hij
    change g (f (F.space.pos^[i] ω)) = g (f (F.space.pos^[j] ω)) at hh
    rw [← F.space.nat_move,← F.space.nat_move,he,he] at hh
    exact Int.ofNat_injective (hw (neg_injective hh))
  have ht : MeasurePreserving F.space.pos μ μ := h.space 1
  have hs : MeasurePreserving F.space.neg μ μ := h.space (-1)
  filter_upwards [orbitLaw_limit ht hf,orbitLaw_reverse_limit ht hs F.space.inverse
    F.space.inverse' hf,law_diffuse ht hf hd] with ω hp hm hn
  apply law_of_orbits hp hm hn hg hinj
  · intro n
    rw [← F.space.nat_move,he]
  intro n
  rw [← F.space.neg_move,he]

end Directions.BandGap.Lift.Rank.Flow
