module

public import Lift30.Ranks.RecoverChart

/-! # A measurable horizontal coordinate on the original state space -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Recover

variable {Ω : Type*} {F : Flow Ω} {ω : Ω} {θ : Ratios}

def attempt (F : Flow Ω) (ω : Ω) (i j : ℤ) (n : ℕ) :=
  F.Swap ω (Denumerable.ofNat ℤ n) i j ∨ ¬∃ k, F.Swap ω k i j

theorem attempt_exists (F : Flow Ω) (ω : Ω) (i j : ℤ) : ∃ n, attempt F ω i j n := by
  by_cases h : ∃ k, F.Swap ω k i j
  · obtain ⟨k,hk⟩ := h
    exact ⟨Encodable.encode k,Or.inl (by simpa only [Denumerable.ofNat_encode] using hk)⟩
  exact ⟨0,Or.inr h⟩

def chosen (F : Flow Ω) (ω : Ω) (i j : ℤ) :=
  if i = j then 0 else Denumerable.ofNat ℤ (Nat.find (attempt_exists F ω i j))

theorem chosen_eq (hc : F.Complete ω) (hs : F.Single ω) :
    chosen F ω = (hc.diagram hs).hit := by
  funext i j
  change chosen F ω i j = hc.contact i j
  by_cases he : i = j
  · simp [chosen,Flow.Complete.contact,he]
  rw [chosen,ite_eq_right he]
  exact hs ((Nat.find_spec (attempt_exists F ω i j)).resolve_right (not_not.mpr (hc i j he)))
    (hc.swap he)

def chart (F : Flow Ω) (R : Ω → Ratios) (ω : Ω) :=
  readX (fun i j => dial (R ω) (chosen F ω i j)) (F.speed ω)

theorem chart_eq (hc : F.Complete ω) (hs : F.Single ω) (R : Ω → Ratios) :
    chart F R ω = x (hc.diagram hs) (F.speed ω) (R ω) := by
  unfold chart x time
  rw [chosen_eq hc hs]

variable [MeasurableSpace Ω] {μ : Measure Ω} {R : Ω → Ratios}

theorem measurable_chosen (hs : F.Stationary μ) (i j : ℤ) :
    Measurable (fun ω => chosen F ω i j) := by
  have hm (k : ℤ) : MeasurableSet {ω | F.Swap ω k i j} := by
    simp only [Flow.Swap,Flip,Set.ofPred_or,Set.ofPred_and]
    exact ((measurableSet_lt (hs.ranks _ _) (hs.ranks _ _)).inter
      (measurableSet_lt (hs.ranks _ _) (hs.ranks _ _))).union
      ((measurableSet_lt (hs.ranks _ _) (hs.ranks _ _)).inter
        (measurableSet_lt (hs.ranks _ _) (hs.ranks _ _)))
  by_cases he : i = j
  · simp [chosen,he]
  simp only [chosen,ite_eq_right he]
  refine Measurable.find (f:=fun n _ => Denumerable.ofNat ℤ n)
    (p:=fun n ω => attempt F ω i j n) (fun n => measurable_const) ?_ (fun _ => attempt_exists ..)
  intro n
  simp only [attempt,Set.ofPred_or]
  refine (hm _).union ?_
  change MeasurableSet {ω | ∃ k, F.Swap ω k i j}ᶜ
  rw [Set.ofPred_exists]
  exact (MeasurableSet.iUnion hm).compl

theorem measurable_chart (hs : F.Stationary μ) (hm : MeasurableRatios R) (i : ℤ) :
    Measurable (fun ω => chart F R ω i) := by
  let H := fun ω a b => dial (R ω) (chosen F ω a b)
  have mt (a b : ℤ) : Measurable (fun ω => H ω a b) :=
    measurable_watch (Y:=fun ω => dial (R ω)) (measurable_chosen hs a b) hm.dial
  have mr (a b : ℤ) : Measurable (fun ω => readRatio (H ω) a b) :=
    ((mt b 0).sub (mt a b)).div ((mt a 0).sub (mt a b))
  have hx : Measurable (fun ω => raw (H ω) i) := by
    by_cases he : i = 0
    · simp [raw,he]
    simp only [raw,ite_eq_right he]
    exact Measurable.limsup (f:=fun k ω => readRatio (H ω) i k / readRatio (H ω) 1 k)
      (fun k => (mr i k).div (mr 1 k))
  exact Measurable.ite (measurableSet_lt (hs.measurable_speed 0) (hs.measurable_speed 1))
    hx.neg hx

end Directions.BandGap.Lift.Rank.Recover
