module

public import Directions.Reduction.Trace27Label

/-!
# A single ordinary disintegration and radial derivative force a contradiction
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace Chord

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {B : ℝ × ℝ → Measure ℝ} {Λ ν : Measure ℝ}
    {L : ℝ → ℝ} {G : Set ℝ} {s l k R : ℝ} {r : ℕ → ℝ} {A : ℕ → Set ℝ}

/-- The sign of the second parameter is chosen so that the projection
coordinate in the ordinary layer is s*x-y. -/
def OrdinaryData (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ) (B : ℝ × ℝ → Measure ℝ)
    (G : Set ℝ) (L : ℝ → ℝ) : Prop :=
  ∀ᵐ z ∂parameterArea, z ∈ admissible G → B z = 0 ∨
    (OrdinarySlice ρ z.1 (-z.2) (B z) ∧ DensityAt Λ z.1 (L z.1) ∧
      RationalTests (L z.1) (B z))

def selected (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ) (l : ℝ) : Set (Measure ℝ) :=
  {μ | IsFiniteMeasure μ ∧ ∃ s b t : ℝ,
    OrdinarySlice ρ s b μ ∧ DensityAt Λ s t ∧ t ≤ l+1 ∧ RationalTests t μ}

theorem selected_box [IsFiniteMeasure ρ] (hp : HorizontalBound ρ R) (Λ : Measure ℝ) (l : ℝ) :
    TestedBox (selected ρ Λ l) R (l+1) := by
  rintro μ ⟨hf,s,b,t,ho,_,ht,hc⟩
  exact ⟨hf,ordinary_box ho hp,t,ht,hc⟩

theorem selected_ordinary (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ) (l : ℝ) :
    OrdinaryFamily ρ Λ (l+1) (selected ρ Λ l) := by
  rintro μ ⟨hf,s,b,t,ho,hd,ht,_⟩
  exact ⟨hf,s,b,t,ho,hd,ht⟩

theorem OrdinaryData.draws [∀ z, IsFiniteMeasure (B z)] (ho : OrdinaryData ρ Λ B G L)
    (hr : ∀ j, 0 < r j) (hw : ∀ j, GoodWindow G L s l (precision j) (r j) (A j)) :
    OrdinaryRows sampleSpace (rows B s r A) (selected ρ Λ l) l := by
  intro ε he
  filter_upwards [precision_limit.eventually (eventually_le_nhds he)] with j hj
  filter_upwards [(dilation_regular s (hr j)).ae ho,dilation_inside s (hr j)]
    with ω hω ha
  let z := dilation s (r j) ω
  change (admissible (A j)ᶜ).indicator B z = 0 ∨
    ((admissible (A j)ᶜ).indicator B z ∈ selected ρ Λ l ∧ _)
  by_cases hs : z ∈ admissible (A j)ᶜ
  · obtain ⟨hg,ht⟩ := hw j z ⟨ha,hs⟩
    change (z ∈ admissible G → B z = 0 ∨ _) at hω
    rcases hω hg with he|⟨ho',hd,hc⟩
    · exact Or.inl ((indicator_of_mem hs B).trans he)
    right
    have heq : rows B s r A j ω = B z := indicator_of_mem hs B
    rw [indicator_of_mem hs,heq]
    have hu : L z.1 ≤ l+1 := by linarith only [(abs_le.mp ht).2,precision_le j]
    exact ⟨⟨inferInstance,z.1,-z.2,L z.1,ho',hd,hu,hc⟩,L z.1,ht.trans hj,hc⟩
  · exact Or.inl (indicator_of_notMem hs _)

/-- No second-moment or compactness assumption on random ordinary slices is
required. The only integral identity is the ordinary edge disintegration. -/
theorem atlas_contradiction [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsProbabilityMeasure ν]
    [∀ z, IsFiniteMeasure (B z)]
    (hp : HorizontalBound ρ R) (hw : PlaneScreen ρ Λ) (hv : ObservationBound ρ Λ)
    (h₀ : NoCenterLines ρ) (hm : ScaledMinimum ρ s)
    (hg : MeasurableSet G) (hb : Measurable B) (he : EdgeLaw ρ B G)
    (ho : OrdinaryData ρ Λ B G L) (hn : LabelPoint Λ G L s l)
    (hl : DensityAt Λ s l) (ht : RayData ρ s k ν) (hz : ν {0} = 0)
    (hk : 0 < k) (hd : l ≤ 3 / 2 * k) : False := by
  obtain ⟨r,A,ha,hr,hgood⟩ := hn.choose
  have hsam := he.sampled hb hg ha.2.1 (s := s) (fun j z hz' => (hgood j z hz').1) hr
  exact sampled_contradiction (selected_box hp Λ l) hw (selected_ordinary ρ Λ l)
    hsam (ho.draws hr hgood) ha hv hl h₀ ht hz hk hp hm hd

end Chord

end Trace
end Directions
