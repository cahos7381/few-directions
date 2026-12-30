/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankFlowDiagram

public import Lift30.Ranks.RankFlowLaw

/-!
# Full-measure assembly of marked flow samples
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Flow

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Flow Ω}
    {X : Ω → ℤ → ℝ} {R : Ω → Ratios} {P : Ω → Profile}

structure Marked (F : Flow Ω) (μ : Measure Ω) (X : Ω → ℤ → ℝ) (R : Ω → Ratios) : Prop where
  marks : ∀ i, Measurable (fun ω => X ω i)
  ratios : MeasurableRatios R
  shift : ∀ t k, ∀ᵐ ω ∂μ,
    (∀ i, X (F.root ω t k) (F.rank ω t i-k) = X ω i) ∧
      Rotated (R ω) (R (F.root ω t k)) t
  drawing : ∀ᵐ ω ∂μ, F.Drawing ω (X ω) (R ω)

def relabel (F : Flow Ω) (ω : Ω) (t k : ℤ) : ℤ ≃ ℤ :=
  (Equiv.ofBijective (F.rank ω t) (F.bij ω t)).trans (Equiv.subRight k)

omit [MeasurableSpace Ω] in
theorem relabel_apply (F : Flow Ω) (ω : Ω) (t k i : ℤ) :
    F.relabel ω t k i = F.rank ω t i-k := rfl

structure Represents (F : Flow Ω) (μ : Measure Ω) (X : Ω → ℤ → ℝ)
    (R : Ω → Ratios) (P : Ω → Profile) : Prop where
  source : Source μ P
  ready : ∀ ω, (P ω).Ready
  agrees : ∀ᵐ ω ∂μ, (P ω).d.rank = F.rank ω ∧ (P ω).x = X ω ∧
    (P ω).θ = R ω ∧ (P ω).σ = F.speed ω
  shifts : ∀ t k, ∀ᵐ ω ∂μ, (P ω).Recenter (P (F.root ω t k)) (t,k) (F.relabel ω t k)

theorem Marked.recenter (h : F.Marked μ X R) (hs : F.Stationary μ)
    (he : ∀ᵐ ω ∂μ, (P ω).d.rank = F.rank ω ∧ (P ω).x = X ω ∧
      (P ω).θ = R ω ∧ (P ω).σ = F.speed ω) (t k : ℤ) :
    ∀ᵐ ω ∂μ, (P ω).Recenter (P (F.root ω t k)) (t,k) (F.relabel ω t k) := by
  filter_upwards [he,(hs.root t k).quasiMeasurePreserving.ae he,h.shift t k] with ω hp hq hw
  refine ⟨?_,?_,?_⟩
  · intro j i
    rw [hp.1,hq.1]
    exact F.rank_root ω t k j i
  · intro i
    rw [hp.2.1,hq.2.1]
    exact hw.1 i
  rw [hp.2.2.1,hq.2.2.1]
  exact hw.2

variable [IsFiniteMeasure μ]

theorem Marked.usable (h : F.Marked μ X R) (hs : F.Stationary μ)
    (ht : ∀ᵐ ω ∂μ, F.Single ω) (hi : ∀ᵐ ω ∂μ, Injective (F.speed ω))
    (hx : ∀ᵐ ω ∂μ, Injective (X ω)) :
    ∀ᵐ ω ∂μ, F.Usable ω (X ω) (R ω) := by
  filter_upwards [ht,hs.drifts,hi,hx,h.drawing] with ω ht' hd hi' hx' he
  exact ⟨ht',hd,hi',hx',he⟩

theorem Marked.represents [NeZero μ] (h : F.Marked μ X R) (hs : F.Stationary μ)
    (ht : ∀ᵐ ω ∂μ, F.Single ω) (hi : ∀ᵐ ω ∂μ, Injective (F.speed ω))
    (hx : ∀ᵐ ω ∂μ, Injective (X ω)) :
    ∃ P, F.Represents μ X R P := by
  have hu := h.usable hs ht hi hx
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hu)
  have he : ∀ᵐ ω ∂μ, ω ∉ N := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq])
  have hu' (ω : Ω) (hh : ω ∉ N) : F.Usable ω (X ω) (R ω) := by
    by_contra hn
    exact hh (hN hn)
  obtain ⟨w,hw⟩ := hu.exists
  let P : Ω → Profile := fun ω => if hh : ω ∈ N then hw.profile else (hu' ω hh).profile
  have ha : ∀ᵐ ω ∂μ, (P ω).d.rank = F.rank ω ∧ (P ω).x = X ω ∧
      (P ω).θ = R ω ∧ (P ω).σ = F.speed ω := by
    filter_upwards [he] with ω hω
    simp only [P,dite_eq_right hω]
    exact ⟨rfl,rfl,rfl,(hu' ω hω).sigma⟩
  have hmove := h.recenter hs ha
  refine ⟨P,⟨?_,?_,?_,?_⟩,?_,ha,hmove⟩
  · intro j i
    have hr : (fun ω => (P ω).d.rank j i) =
        (fun ω => if ω ∈ N then F.rank w j i else F.rank ω j i) := by
      ext ω
      by_cases hω : ω ∈ N
      · simp only [P,dite_eq_left hω,ite_eq_left hω]; rfl
      simp only [P,dite_eq_right hω,ite_eq_right hω]; rfl
    rw [hr]
    exact Measurable.ite hm measurable_const (hs.ranks j i)
  · intro i
    have hr : (fun ω => (P ω).x i) =
        (fun ω => if ω ∈ N then X w i else X ω i) := by
      ext ω
      by_cases hω : ω ∈ N
      · simp only [P,dite_eq_left hω,ite_eq_left hω]; rfl
      simp only [P,dite_eq_right hω,ite_eq_right hω]; rfl
    rw [hr]
    exact Measurable.ite hm measurable_const (h.marks i)
  · intro i j
    have hr : (fun ω => (P ω).θ i j) =
        (fun ω => if ω ∈ N then R w i j else R ω i j) := by
      ext ω
      by_cases hω : ω ∈ N
      · simp only [P,dite_eq_left hω,ite_eq_left hω]; rfl
      simp only [P,dite_eq_right hω,ite_eq_right hω]; rfl
    rw [hr]
    exact Measurable.ite hm measurable_const (h.ratios i j)
  · intro p
    refine ⟨_,hs.root p.1 p.2,?_⟩
    exact (hmove p.1 p.2).mono fun _ hw' => ⟨_,hw'⟩
  intro ω
  by_cases hω : ω ∈ N
  · simp only [P,dite_eq_left hω]
    exact hw.ready
  simp only [P,dite_eq_right hω]
  exact (hu' ω hω).ready

end Directions.BandGap.Lift.Rank.Flow
