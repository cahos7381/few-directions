module

public import Lift30.Incidence.SecantFrame

/-! # Generating an entire locally finite clock from bounded heavy times

The combinatorial hypotheses are two kinds of frames. A large heavy time
is produced by a frame with strictly smaller heavy times. Each arbitrary
pair is covered by a frame using some heavy times. Nothing else is needed
from the sizes or densities of the heavy labels at this stage.
-/

@[expose] public section

noncomputable section
namespace Lift30

open IntermediateField

variable {I : Type*} {v u : I → ℝ} {D : Set ℝ} {M : ℝ}

def secantTimes (v u : I → ℝ) : Set ℝ :=
  {t | ∃ i j, i ≠ j ∧ secTime v u i j = t}

def heavyBelow (D : Set ℝ) (R : ℝ) : Set ℝ := {t | t ∈ D ∧ |t| ≤ R}

structure ClockCover (v u : I → ℝ) (D : Set ℝ) (M : ℝ) : Prop where
  speeds : Function.Injective v
  heavy : D ⊆ secantTimes v u
  finite : ∀ R, (heavyBelow D R).Finite
  shorten : ∀ t ∈ D, M < |t| → ∃ p q, p ≠ q ∧ secTime v u p q = t ∧
    SecantFrame v u {s | s ∈ D ∧ |s| < |t|} p q
  cover : ∀ p q, p ≠ q → SecantFrame v u D p q

namespace ClockCover

variable (H : ClockCover v u D M)

include H

/-- The rank used for induction is the number of distinct heavy times in
the closed sublevel set. It works even with ties at opposite times. -/
theorem rank_lt {s t : ℝ} (ht : t ∈ D) (hst : |s| < |t|) :
    (heavyBelow D |s|).ncard < (heavyBelow D |t|).ncard := by
  apply Set.ncard_lt_ncard _ (H.finite _)
  refine ⟨fun _ hx => ⟨hx.1,hx.2.trans hst.le⟩, ?_⟩
  intro h
  exact hst.not_ge (h (show t ∈ heavyBelow D |t| from ⟨ht,le_rfl⟩)).2

theorem heavy_generated : D ⊆ (adjoin ℚ (heavyBelow D M) : Set ℝ) := by
  let rank := fun t : ℝ => (heavyBelow D |t|).ncard
  intro t
  induction t using (measure rank).wf.induction with
  | h t ih =>
    intro ht
    rcases le_or_gt |t| M with hsmall | hlarge
    · exact subset_adjoin ℚ _ ⟨ht,hsmall⟩
    obtain ⟨p,q,_,he,hf⟩ := H.shorten t ht hlarge
    have hD : {s | s ∈ D ∧ |s| < |t|} ⊆ (adjoin ℚ (heavyBelow D M) : Set ℝ) := by
      intro s hs
      exact ih s (H.rank_lt ht hs.2) hs.1
    exact he ▸ hf.secant H.speeds hD

/-- Including a zero from a repeated point in this auxiliary statement
does not add it to the actual clock unless it is a genuine secant. -/
theorem all_secants (i j : I) :
    secTime v u i j ∈ adjoin ℚ (heavyBelow D M) := by
  by_cases he : i = j
  · simp [he,secTime]
  exact (H.cover i j he).secant H.speeds H.heavy_generated

theorem all_chart {p q : I} (hpq : p ≠ q) (i : I) :
    Chart (adjoin ℚ (heavyBelow D M)) v u p q i :=
  (H.cover p q hpq).chart_all H.speeds H.all_secants p q i

theorem field_eq :
    adjoin ℚ (secantTimes v u) = adjoin ℚ (heavyBelow D M) := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro t ⟨i,j,_,rfl⟩
    exact H.all_secants i j
  · apply adjoin_le_iff.mpr
    exact fun _ ht => subset_adjoin ℚ _ (H.heavy ht.1)

theorem seed :
    ∃ E : Set ℝ, E.Finite ∧ E ⊆ D ∧ E ⊆ secantTimes v u ∧
      adjoin ℚ (secantTimes v u) = adjoin ℚ E :=
  ⟨heavyBelow D M, H.finite M, fun _ ht => ht.1, fun _ ht => H.heavy ht.1, H.field_eq⟩

theorem finite_type : Algebra.EssFiniteType ℚ (adjoin ℚ (secantTimes v u)) := by
  rw [H.field_eq]
  exact essFiniteType_iff.mpr (fg_adjoin_of_finite (H.finite M))

theorem chart {p q : I} (hpq : p ≠ q) (i : I) :
    Chart (adjoin ℚ (secantTimes v u)) v u p q i := by
  rw [H.field_eq]
  exact H.all_chart hpq i

end ClockCover

end Lift30
