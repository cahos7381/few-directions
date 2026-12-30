/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankFraction

public import Lift30.Ranks.RankRescale

/-!
# Recovering the clock measurably from bounded observations
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

def candidate (θ : Ratios) (n : ℕ) :=
  Peak θ (Denumerable.ofNat ℤ n) ∨ ¬∃ h, Peak θ h

theorem candidate_exists (θ : Ratios) : ∃ n, candidate θ n := by
  by_cases he : ∃ h, Peak θ h
  · obtain ⟨h,hh⟩ := he
    exact ⟨Encodable.encode h,Or.inl (by simpa only [Denumerable.ofNat_encode] using hh)⟩
  exact ⟨0,Or.inr he⟩

def pivot (θ : Ratios) := Denumerable.ofNat ℤ (Nat.find (candidate_exists θ))

theorem pivot_peak {θ : Ratios} (he : ∃ h, Peak θ h) : Peak θ (pivot θ) :=
  (Nat.find_spec (candidate_exists θ)).resolve_right (not_not.mpr he)

def lengthAt (θ : Ratios) (h i : ℤ) : ℝ :=
  (∑ k ∈ range i.toNat, ratio θ k h) - ∑ k ∈ range (-i).toNat, ratio θ (-(k:ℤ)-1) h

def dial (θ : Ratios) (i : ℤ) := lengthAt θ (pivot θ) i

theorem lengthAt_zero (θ : Ratios) (h : ℤ) : lengthAt θ h 0 = 0 := by simp [lengthAt]

theorem lengthAt_step (θ : Ratios) (h i : ℤ) :
    lengthAt θ h (i+1)-lengthAt θ h i = ratio θ i h := by
  unfold lengthAt
  rcases le_or_gt 0 i with hi|hi
  · rw [show (i+1).toNat=i.toNat+1 by omega,show (-(i+1)).toNat=0 by omega,
      show (-i).toNat=0 by omega,sum_range_succ,Int.toNat_of_nonneg hi]
    ring
  rw [show (-i).toNat=(-(i+1)).toNat+1 by omega,show (i+1).toNat=0 by omega,
    show i.toNat=0 by omega,sum_range_succ,show -(((-(i+1)).toNat):ℤ)-1=i by omega]
  ring

theorem Observes.calibrate {t : Clock} {θ : Ratios} (h : Observes θ t)
    {e : ℤ} (he : Peak θ e) : Calibrates t e (lengthAt θ e) := by
  obtain ⟨τ,hτ⟩ := h.reads.calibrate he
  have hs (i : ℤ) : τ (i+1)-τ i = ratio θ i e := by
    apply tendsto_nhds_unique ((hτ (i+1)).sub (hτ i))
    apply (h.finite (he i)).congr'
    filter_upwards with n
    simp only [lag,← sub_div,sub_sub_sub_cancel_right]
  suffices τ = lengthAt θ e from this ▸ hτ
  funext i
  induction i using Int.induction_on with
  | zero => rw [hτ.zero,lengthAt_zero]
  | succ i ih => linarith only [ih,hs i,lengthAt_step θ e i]
  | pred i ih =>
    have ht := hs (-(i:ℤ)-1)
    have hl := lengthAt_step θ e (-(i:ℤ)-1)
    rw [sub_add_cancel] at ht hl
    linarith only [ih,ht,hl]

variable {Ω : Type*} [MeasurableSpace Ω] {R : Ω → Ratios}

def MeasurableRatios (R : Ω → Ratios) : Prop := ∀ e h, Measurable (fun ω => R ω e h)

theorem MeasurableRatios.peak (h : MeasurableRatios R) (i : ℤ) :
    MeasurableSet {ω | Peak (R ω) i} := by
  unfold Peak
  rw [Set.ofPred_forall]
  exact .iInter fun e => measurableSet_lt (h e i) measurable_const

theorem MeasurableRatios.candidate (h : MeasurableRatios R) (n : ℕ) :
    MeasurableSet {ω | candidate (R ω) n} := by
  change MeasurableSet ({ω | Peak (R ω) (Denumerable.ofNat ℤ n)} ∪ {ω | ∃ i, Peak (R ω) i}ᶜ)
  rw [Set.ofPred_exists]
  exact (h.peak _).union (.compl (.iUnion h.peak))

theorem MeasurableRatios.lengthAt (h : MeasurableRatios R) (e i : ℤ) :
    Measurable (fun ω => lengthAt (R ω) e i) := by
  have hr (k : ℤ) : Measurable (fun ω => ratio (R ω) k e) :=
    (h k e).div (measurable_const.sub (h k e))
  exact (Finset.measurable_sum (range i.toNat) fun k _ => hr k).sub
    (Finset.measurable_sum (range (-i).toNat) fun k _ => hr (-(k:ℤ)-1))

theorem MeasurableRatios.dial (h : MeasurableRatios R) (i : ℤ) :
    Measurable (fun ω => dial (R ω) i) := by
  exact Measurable.find
    (f:=fun n ω => Rank.lengthAt (R ω) (Denumerable.ofNat ℤ n) i)
    (p:=fun n ω => Rank.candidate (R ω) n) (fun _ => h.lengthAt _ i)
    h.candidate (fun ω => candidate_exists (R ω))

end Directions.BandGap.Lift.Rank
