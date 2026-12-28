module

public import Directions.Rigidity.JamisonSignedBounds
public import Directions.Rigidity.JamisonContinuousPencils
public import Directions.Rigidity.JamisonOrdinaryBridge

/-!
# Two disjoint signed samples and their masked limits
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mast

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}
open Sail Trace.SampleScreen Trace.LayerBridge Wiring Canopy Fekete
variable {p : Polynomial ℝ} {N s t q : ℝ} {χ : Set ℂ}


structure Samples (Q H L J : ℕ → Finset ℂ) (μ Λ : Measure ℂ) (S T U : Set ℂ)
    (C α B : ℝ) : Prop where
  left : MeasurableSet S
  right : MeasurableSet T
  kept : MeasurableSet U
  regular : ∀ᶠ i in atTop, Regular (Q i)
  apart : ∀ᶠ i in atTop, Disjoint (L i) (J i)
  domain : Patch Q H (fun i => L i ∪ J i) μ Λ (mark (S ∪ T)) (mark U)
    (fun i => Spire.signs (L i)) C α B
  plus : Cloud atTop Q L (μ.restrict S) C α B
  minus : Cloud atTop Q J (μ.restrict T) C α B
  nonvertical : ∀ᵐ d ∂Λ, d ≠ -1

theorem Samples.along (h : Samples Q H L J μ Λ S T U C α B) (hs : StrictMono φ) :
    Samples (Q ∘ φ) (H ∘ φ) (L ∘ φ) (J ∘ φ) μ Λ S T U C α B :=
  ⟨h.left,h.right,h.kept,hs.tendsto_atTop.eventually h.regular,
    hs.tendsto_atTop.eventually h.apart,h.domain.along hs,
    Canopy.along h.plus hs,Canopy.along h.minus hs,h.nonvertical⟩

def filtered (Q : ℕ → Finset ℂ) (S : Set ℂ) := fun i => (Q i).filter (· ∈ S)

theorem mem_filtered {i : ℕ} : x ∈ filtered Q S i ↔ x ∈ Q i ∧ x ∈ S := by
  unfold filtered
  exact mem_filter

variable [IsFiniteMeasure μ]

theorem samples (h : Cloud atTop Q Q μ C α B) (hB : 0<B) (hl : ArcLimit Q Λ)
    (hr : ∀ᶠ i in atTop, Regular (Q i)) (hn : ∀ᵐ d ∂Λ,d≠-1)
    (hs : ContinuityMask μ S) (ht : ContinuityMask μ T) (hu : ContinuityMask μ U)
    (hd : Disjoint S T) (ha : S∪T ⊆ U) :
    Samples Q (filtered Q U) (filtered Q S) (filtered Q T) μ Λ S T U C α B := by
  have he (i : ℕ) : filtered Q S i ∪ filtered Q T i = filtered Q (S∪T) i := by
    ext x
    simp [filtered,and_or_left]
  refine ⟨hs.measurable,ht.measurable,hu.measurable,hr,Eventually.of_forall ?_,?_,
    cloud_filter h hs,cloud_filter h ht,hn⟩
  · intro i
    exact Finset.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp hd (mem_filter.mp hx).2 (mem_filter.mp hy).2
  refine ⟨hB,h,hl,fraction_mark (hs.union ht).measurable,fraction_mark hu.measurable,?_,?_,
    Eventually.of_forall ?_,Eventually.of_forall ?_⟩
  · simp_rw [he,part_mark μ (hs.union ht).measurable]
    exact cloud_filter h (hs.union ht)
  · rw [part_mark μ hu.measurable]
    exact cloud_filter h hu
  · intro i
    rw [he]
    exact fun _ hx => mem_filtered.mpr ⟨(mem_filtered.mp hx).1,ha (mem_filtered.mp hx).2⟩
  intro i x _
  simp only [Spire.signs]
  split <;> simp

end Mast

end Directions
