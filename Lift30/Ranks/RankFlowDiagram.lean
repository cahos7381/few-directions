/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankFlowHits
public import Lift30.Ranks.RankProcess

/-!
# Completing a flow sample to a profile
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Flow

variable {Ω : Type*} {F : Flow Ω} {ω : Ω} {x : ℤ → ℝ} {θ : Ratios}

def Drawing (F : Flow Ω) (ω : Ω) (x : ℤ → ℝ) (θ : Ratios) : Prop :=
  ∃ t X U : Clock, Layered θ t ∧
    (∀ j i k, F.Swap ω j i k → F.rank ω j i < F.rank ω j k →
      ∀ᶠ n in atTop, X n i < X n k) ∧
    (∀ j i k, F.Swap ω j i k →
      ∀ᶠ n in atTop, U n i-U n k = (X n i-X n k)*t n j) ∧
    ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i))

def Complete.contact (hc : F.Complete ω) (i k : ℤ) : ℤ :=
  if h : i ≠ k then (hc i k h).choose else 0

theorem Complete.swap (hc : F.Complete ω) {i k : ℤ} (hi : i ≠ k) :
    F.Swap ω (hc.contact i k) i k := by
  rw [contact,dite_eq_left hi]
  exact (hc i k hi).choose_spec

def Complete.diagram (hc : F.Complete ω) (hs : F.Single ω) : Diagram where
  rank := F.rank ω
  hit := hc.contact
  bij := F.bij ω
  order hlr hi := hs.flip_iff hlr (hc.swap hi)

theorem Complete.matchings (hc : F.Complete ω) (hs : F.Single ω) :
    (hc.diagram hs).Matching := by
  intro i k l hk hl hh
  have hf := hc.swap hk
  change hc.contact i k = hc.contact i l at hh
  rw [hh] at hf
  exact F.swap_matching hf (hc.swap hl)

structure Usable (F : Flow Ω) (ω : Ω) (x : ℤ → ℝ) (θ : Ratios) : Prop where
  single : F.Single ω
  drift : F.Travelling ω
  speed : Injective (F.speed ω)
  marked : Injective x
  drawing : F.Drawing ω x θ

namespace Usable

variable (h : F.Usable ω x θ)

include h in
theorem complete : F.Complete ω := h.drift.complete h.speed

include h in
theorem observed : ∃ t, Observes θ t := by
  obtain ⟨t,_,_,ho,_⟩ := h.drawing
  exact ho.observes

def profile : Profile where
  d := h.complete.diagram h.single
  matchings := h.complete.matchings h.single
  x := x
  θ := θ
  exists_clock := h.observed

theorem ready : h.profile.Ready := by
  refine ⟨F.initial ω,?_,⟨F.speed ω,h.drift,h.speed⟩,h.marked,?_⟩
  · intro j i
    exact (F.displacement ω j i).trans (by omega)
  obtain ⟨t,X,U,ho,hr,he,hx⟩ := h.drawing
  refine ⟨t,X,U,ho,?_,?_,hx⟩
  · intro i k hh
    have hi : i ≠ k := ne_of_apply_ne _ hh.ne
    exact hr _ i k (h.complete.swap hi) hh
  intro i k hi
  exact he _ i k (h.complete.swap hi)

theorem sigma : h.profile.σ = F.speed ω := Profile.sigma_eq h.drift

end Usable

end Directions.BandGap.Lift.Rank.Flow
