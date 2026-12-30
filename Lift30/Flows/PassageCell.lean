/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageMarks
public import Lift30.Flows.PassageIntegral
public import Lift30.Local.LocalAlong

/-!
# Measurable records of marked crossings
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

open Rank Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} 
  {F : Flow Ω} {P : Ω → Profile} {R : Ω → CrossingRow}
  {p : Profile} {r : CrossingRow}

variable {E : Type*} [NormedField E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {V : Ω → ℤ → E} {η : Ω → ProbabilityMeasure (ℝ × E)}
  {Q : ∀ x, (R x).Schedule} {c : ℕ → ℝ × E} {n : ℕ} {k : ℕ × ℕ}


def entry (q : r.Schedule) (v : ℤ → E) (c : ℕ → ℝ × E) (n : ℕ) (k : ℕ × ℕ)
    (i j : ℤ) := q.occupied i j * pairHat c n k (q.cellMarks v i j)

def Seen (r : CrossingRow) (i j a b : ℤ) := a ≠ b ∧ r.rank a j = i ∧ r.label a b = j

variable {i j a b : ℤ}

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
theorem entry_eq (q : r.Schedule) (v : ℤ → E) (h : Seen r i j a b) :
    entry q v c n k i j = pairHat c n k (r.point v a, r.point v b) := by
  have hc : r.cell (a,b) = (i,j) := by simp only [CrossingRow.cell,h.2.2,h.2.1]
  have hh := q.cover (a,b) h.1
  rw [hc] at hh
  unfold entry CrossingRow.Schedule.occupied CrossingRow.Schedule.cellMarks
  simp only [hh,ite_eq_right h.1,one_mul]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
theorem entry_zero (q : r.Schedule) (v : ℤ → E) (h : ¬∃ a b, Seen r i j a b) :
    entry q v c n k i j = 0 := by
  have he : (q.pair (i,j)).1 = (q.pair (i,j)).2 := by
    by_contra hd
    have hh := q.valid (i,j) hd
    simp only [CrossingRow.cell,Prod.mk.injEq] at hh
    exact h ⟨_,_,hd,by have ht := hh.1; rw [hh.2] at ht;exact ht,hh.2⟩
  simp [entry,CrossingRow.Schedule.occupied,he]

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
theorem entry_bound (q : r.Schedule) (v : ℤ → E) :
    |entry q v c n k i j| ≤ 1 := by
  rw [entry,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (q.occupied_bound _ _)).trans
    (pairHat_bound _ _ _ _)

theorem Rows.measurable_seen (h : Rows μ P R) (i j a b : ℤ) :
    MeasurableSet {x | Seen (R x) i j a b} := by
  by_cases ha : a = b
  · simp [Seen,ha]
  simp only [Seen,ne_eq,ha,not_false_eq_true,true_and]
  exact (measurableSet_eq_fun (h.rank a j) measurable_const).inter
    (measurableSet_eq_fun (h.label a b ha) measurable_const)

theorem Rows.measurable_entry (h : Rows μ P R) (hv : ∀ a, Measurable fun x => V x a)
    (i j : ℤ) : Measurable (fun x => entry (Q x) (V x) c n k i j) := by
  intro S hS
  let A := fun a b => {x | Seen (R x) i j a b}
  let B := fun a b => {x | pairHat c n k ((R x).point (V x) a,(R x).point (V x) b) ∈ S}
  have hm (a b) : MeasurableSet (B a b) :=
    ((continuous_pairHat _ _ _).measurable.comp
      (((h.v a).prodMk (hv a)).prodMk ((h.v b).prodMk (hv b)))) hS
  have he : (fun x => entry (Q x) (V x) c n k i j) ⁻¹' S =
      ((⋃ a, ⋃ b, A a b)ᶜ ∩ { _x | (0:ℝ) ∈ S }) ∪ ⋃ a, ⋃ b, A a b ∩ B a b := by
    ext x
    simp only [Set.mem_preimage,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,
      Set.mem_iUnion,Set.mem_ofPred_eq,A,B]
    constructor
    · intro hx
      by_cases hs : ∃ a b, Seen (R x) i j a b
      · obtain ⟨a,b,hh⟩ := hs
        exact .inr ⟨a,b,hh,(entry_eq (Q x) (V x) hh) ▸ hx⟩
      exact .inl ⟨hs,(entry_zero (Q x) (V x) hs) ▸ hx⟩
    rintro (⟨hs,hx⟩|⟨a,b,hs,hx⟩)
    · rwa [entry_zero _ _ hs]
    rwa [entry_eq _ _ hs]
  rw [he]
  exact (((MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    h.measurable_seen i j a b).compl).inter (MeasurableSet.const _)).union
    (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
      (h.measurable_seen i j a b).inter (hm a b))

def record (Q : ∀ x, (R x).Schedule) (V : Ω → ℤ → E) (c : ℕ → ℝ × E) (n : ℕ)
    (k : ℕ × ℕ) (x : Ω) := entry (Q x) (V x) c n k 0 0

end Directions.BandGap.Lift.Passage
