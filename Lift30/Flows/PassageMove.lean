/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageCell

/-!
# Transport of a cell record to the moving origin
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


variable {s : CrossingRow} {w : Profile} {t a : ℤ} {e : ℤ ≃ ℤ}

theorem Aligned.seen (hr : Aligned p r) (hs : Aligned w s)
    (hm : p.Recenter w (t,a) e) (i j : ℤ) :
    Seen r a t i j ↔ Seen s 0 0 (e i) (e j) := by
  by_cases hi : i = j
  · simp [Seen,hi]
  simp only [Seen,hi,e.injective.ne hi,ne_eq,not_false_eq_true,
    true_and,hr.rank,hs.rank,hr.label,hs.label,hm.ranks,add_zero,hm.hit hi]
  omega

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
theorem entry_move {v z : ℤ → E} (q : r.Schedule) (q' : s.Schedule)
    (he : ∀ i j, Seen r a t i j ↔ Seen s 0 0 (e i) (e j))
    (hm : ∀ i, s.point z (e i) = r.point v i) :
    entry q' z c n k 0 0 = entry q v c n k a t := by
  by_cases hh : ∃ i j, Seen r a t i j
  · obtain ⟨i,j,hij⟩ := hh
    rw [entry_eq _ _ hij,entry_eq _ _ ((he i j).mp hij),hm,hm]
  have hz : ¬∃ i j, Seen s 0 0 i j := by
    rintro ⟨i,j,hij⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact hh ⟨i,j,(he i j).mpr hij⟩
  rw [entry_zero _ _ hz, entry_zero _ _ hh]

theorem Rows.record_root (h : Rows μ P R) (m : Population μ F P V η) (t a : ℤ) :
    ∀ᵐ x ∂μ, record Q V c n k (F.root x t a) = entry (Q x) (V x) c n k a t := by
  obtain ⟨_,_,f⟩ := m.rows.represents
  have ht := (m.rows.stationary.root t a).quasiMeasurePreserving.ae h.aligns
  filter_upwards [h.aligns,ht,f.shifts t a,m.moved t a] with x hx hy he hm
  change Aligned (P (F.root x t a)) (R (F.root x t a)) at hy
  apply entry_move _ _ (hx.seen hy he)
  intro i
  rw [CrossingRow.point,CrossingRow.point,hx.v,hy.v]
  exact hm i

theorem Rows.record_follow (h : Rows μ P R) (m : Population μ F P V η) :
    ∀ᵐ x ∂μ, ∀ t, record Q V c n k (F.follow.move t x) =
      entry (Q x) (V x) c n k (F.rank x t 0) t := by
  have hf := h.record_root (Q := Q) (c := c) (n := n) (k := k) m
  filter_upwards [ae_all_iff.mpr fun t => ae_all_iff.mpr (hf t)] with x hx t
  exact hx t (F.rank x t 0)

end Directions.BandGap.Lift.Passage
