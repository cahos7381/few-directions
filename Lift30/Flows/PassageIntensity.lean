/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageCount

/-!
# Conditional intensity of the marked space-time process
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


omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [MeasurableSpace Ω] in
theorem record_bound (x : Ω) : |record Q V c n k x| ≤ 1 :=
  entry_bound _ _

theorem Rows.measurable_record (h : Rows μ P R) (m : Population μ F P V η) :
    Measurable (record Q V c n k) := h.measurable_entry m.stable.measurable 0 0

theorem Rows.follow_mean [IsFiniteMeasure μ] (h : Rows μ P R) (m : Population μ F P V η) :
    ∀ᵐ x ∂μ, upper F.follow.pos (record Q V c n k) x =
      partnerTest c n k (η x) (rootPaint P V x) := by
  obtain ⟨_,_,f⟩ := m.rows.represents
  filter_upwards [h.sum_identity (Q := Q) (c := c) (n := n) (k := k) m,
    m.law.convergence,m.orbit,f.normal,m.rows.input] with x hx hc he hn hi
  apply Tendsto.limsup_eq
  have ht := test_limit (c := c) (n := n) (p := k) hc he hn (fun _ => rfl) hi.speed
  simpa only [birkhoffAverage,smul_eq_mul,hx,div_eq_inv_mul,rootPaint] using ht

theorem Rows.intensity [IsFiniteMeasure μ] (h : Rows μ P R) (m : Population μ F P V η) :
    ∀ᵐ x ∂μ, upper F.time.pos (upper F.space.pos (record Q V c n k)) x =
      ∫ a, pairHat c n k a ∂cellIntensity (η x : Measure (ℝ × E)) := by
  have he := h.follow_mean (Q := Q) (c := c) (n := n) (k := k) m
  have hf (i : ℤ) := (m.rows.stationary.space i).quasiMeasurePreserving.ae he
  have hm := m.rows.stationary.means
    (h.measurable_record (Q := Q) (c := c) (n := n) (k := k) m) record_bound
  filter_upwards [hm,ae_all_iff.mpr hf,m.law.convergence,m.bounded] with x hx hh hc hb
  rw [← hx,← partner_integral hb]
  apply Tendsto.limsup_eq
  refine (orbit_bounded hc.pos (partnerTest c n k (η x))).congr' ?_
  filter_upwards with N
  rw [birkhoffAverage,birkhoffAverage]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← F.space.nat_move,hh,m.law.fixed]
  rfl

end Directions.BandGap.Lift.Passage
