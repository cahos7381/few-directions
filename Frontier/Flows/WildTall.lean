/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildFar

/-!
# A nontrivial clock forces unbounded vertical coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {x v u τ : ℤ → ℝ} {j : ℤ}

theorem spreads (hu : Monotone u) {c : ℝ} (hc : 0 < c)
    (he : ∀ m, ∃ i k, m < i ∧ c ≤ u k - u i) : Tendsto u atTop atTop := by
  apply hu.tendsto_atTop_atTop
  intro b
  by_contra! hb
  have ha : BddAbove (Set.range u) := ⟨b,by rintro _ ⟨i,rfl⟩; exact (hb i).le⟩
  obtain ⟨_,⟨m,rfl⟩,hm⟩ := exists_lt_of_lt_csSup (Set.range_nonempty u)
    (sub_lt_self (sSup (Set.range u)) hc)
  obtain ⟨i,k,hi,hk⟩ := he m
  linarith only [le_csSup ha (Set.mem_range_self k),hm,hk,hu hi.le]

theorem Levels.rising (hl : Levels d x u τ) (hu : Monotone u)
    {a b ε : ℝ} (he : 0 < ε) (hab : 3*ε ≤ b-a)
    (hp : 0 < τ j ∧ OrderedFar d x j a b ε ∨ τ j < 0 ∧ OrderedFar d x j b a ε) :
    Tendsto u atTop atTop := by
  have hj : 0 < |τ j| := abs_pos.mpr (hp.elim (fun h => h.1.ne') (fun h => h.1.ne))
  apply spreads hu (mul_pos hj he)
  intro m
  rcases hp with ⟨hp,ho⟩|⟨hp,ho⟩
  · obtain ⟨i,k,hi,_,hr,ha,hb⟩ := ho m
    refine ⟨i,k,hi,?_⟩
    have hd : ε ≤ x k - x i := by linarith only [abs_le.mp ha,abs_le.mp hb,hab]
    rw [abs_of_pos hp]
    linarith only [hl hr,mul_le_mul_of_nonneg_left hd hp.le]
  obtain ⟨i,k,hi,_,hr,ha,hb⟩ := ho m
  refine ⟨i,k,hi,?_⟩
  have hd : ε ≤ x i - x k := by linarith only [abs_le.mp ha,abs_le.mp hb,hab]
  rw [abs_of_neg hp]
  linarith only [hl hr,mul_le_mul_of_nonneg_left hd (neg_nonneg.mpr hp.le)]

theorem Levels.tall (hl : Levels d x u τ) (hu : Monotone u) (hw : Windows d x v)
    (ht : Monotone τ) {p q e : ℤ} (hx : x p < x q) (he : τ e < τ (e+1)) :
    Tendsto u atTop atTop := by
  let ε := (x q-x p)/3
  have hε : 0 < ε := by unfold ε; linarith
  have hab : 3*ε ≤ x q-x p := by unfold ε; linarith
  by_cases hp : 0 < τ (e+1)
  · obtain ⟨N,hN⟩ := hw.ordered p q hε
    let j : ℤ := max (e+1) (N:ℤ)
    exact hl.rising hu hε hab (.inl ⟨hp.trans_le (ht (le_max_left ..)),hN j (by unfold j; omega)⟩)
  obtain ⟨N,hN⟩ := hw.ordered q p hε
  let j : ℤ := min e (-(N:ℤ))
  exact hl.rising hu hε hab (.inr ⟨lt_of_le_of_lt (ht (min_le_left ..)) (by linarith),
    hN j (by unfold j; omega)⟩)

end Directions.BandGap.Lift.Rank.Wild
