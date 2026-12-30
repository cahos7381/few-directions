/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankFlowLaw
public import Lift30.Ranks.RankProcess

/-!
# A profile carried by a stationary flow supplies normalized rows
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Flow

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Flow Ω} {P : Ω → Profile}

structure Presents (F : Flow Ω) (μ : Measure Ω) (P : Ω → Profile) : Prop where
  ranks : ∀ ω, (P ω).d.rank = F.rank ω
  marks : ∀ i, Measurable (fun ω => (P ω).x i)
  ratios : MeasurableRatios (fun ω => (P ω).θ)
  shift : ∀ t k, ∀ᵐ ω ∂μ,
    (∀ i, (P (F.root ω t k)).x (F.rank ω t i-k) = (P ω).x i) ∧
      Rotated (P ω).θ (P (F.root ω t k)).θ t

theorem Presents.source (h : F.Presents μ P) (hs : F.Stationary μ) : Source μ P := by
  refine ⟨?_,h.marks,h.ratios,?_⟩
  · intro j i
    simp only [h.ranks]
    exact hs.ranks j i
  intro w
  refine ⟨_,hs.root w.1 w.2,?_⟩
  filter_upwards [h.shift w.1 w.2] with ω hw
  let e := (Equiv.ofBijective (F.rank ω w.1) (F.bij ω w.1)).trans (Equiv.subRight w.2)
  refine ⟨e,?_,hw.1,hw.2⟩
  intro j i
  rw [h.ranks,h.ranks]
  exact F.rank_root ω w.1 w.2 j i

variable [IsFiniteMeasure μ]

theorem Presents.drifts (h : F.Presents μ P) (hs : F.Stationary μ) :
    ∀ᵐ ω ∂μ, (P ω).d.Drifts (F.speed ω) := by
  filter_upwards [hs.drifts] with ω hw i
  rw [h.ranks]
  exact hw i

theorem Presents.ready (h : F.Presents μ P) (hs : F.Stationary μ)
    (hi : ∀ᵐ ω ∂μ, Injective (F.speed ω)) (hx : ∀ᵐ ω ∂μ, Injective (P ω).x)
    (hd : ∀ᵐ ω ∂μ, (P ω).Drawn) :
    ∀ᵐ ω ∂μ, (P ω).Ready := by
  filter_upwards [h.drifts hs,hi,hx,hd] with ω hw hv hm he
  refine ⟨?_,?_,⟨_,hw,hv⟩,hm,he⟩
  · intro i
    rw [h.ranks,F.initial]
  intro j i
  rw [h.ranks]
  exact (F.displacement ω j i).trans (by omega)

theorem Presents.law (h : F.Presents μ P) (hs : F.Stationary μ)
    (hi : ∀ᵐ ω ∂μ, Injective (F.speed ω)) : ∀ᵐ ω ∂μ, Law (P ω).V := by
  filter_upwards [h.drifts hs,hs.speed_law hi] with ω hd hl
  unfold Profile.V
  rw [Profile.sigma_eq (p:=P ω) hd]
  exact hl

theorem Presents.rows (h : F.Presents μ P) (hs : F.Stationary μ)
    (hi : ∀ᵐ ω ∂μ, Injective (F.speed ω)) (hx : ∀ᵐ ω ∂μ, Injective (P ω).x)
    (hd : ∀ᵐ ω ∂μ, (P ω).Drawn) :
    Tail.Process μ (fun ω => (P ω).grid) (fun ω => (P ω).V) (fun ω => (P ω).U) ∧
      ∀ᵐ ω ∂μ, Tail.Preliminary (P ω).grid (P ω).V (P ω).U (P ω).T ∧
        Tail.Readback (P ω).grid (P ω).V (P ω).U (P ω).T := by
  have hp := h.source hs
  have hr := h.ready hs hi hx hd
  refine ⟨hp.process hr,?_⟩
  filter_upwards [hp.rows hr,h.law hs hi] with ω hw hl
  exact hw hl

end Directions.BandGap.Lift.Rank.Flow
