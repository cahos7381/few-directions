/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalFlagCharts
/-!
# A finite time flag avoids every realized clock value
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift

open Rank Projective

variable {Ω K E : Type} [MeasurableSpace Ω] [Field K] [NormedField E]
    [MeasurableSpace E] [ProperSpace E] [BorelSpace E]
    {φ : K →+* E} {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Flow Ω} {P : Ω → Profile} {Q D : Ω → ℤ → K × K}
    {g : Ω → Projective.Matrix K} {V Y S : Ω → ℤ → E} {c : Ω → E}

omit [MeasurableSpace E] [ProperSpace E] [BorelSpace E] [MeasurableSpace Ω] in
theorem ProjectiveClock.ray_iff {s : ℤ → E} {d : ℤ → K × K}
    (h : ProjectiveClock φ (fun j => (d j).1) (fun j => (d j).2) s)
    (hn : ∀ j, d j ≠ 0) (i j : ℤ) :
    s i = s j ↔ Ray (d i) (d j) := by
  have he := not_congr (h.ne_iff i j)
  simp only [ne_eq,not_not] at he
  have hx : clockMinor (fun k => (d k).1) (fun k => (d k).2) i j =
      -cross (d i) (d j) := by simp only [clockMinor,cross];ring
  rw [he,hx,neg_eq_zero]
  exact ⟨ray_of_cross (hn i) (hn j),Ray.parallel⟩

theorem LocalChartData.avoid_second (hd : LocalChartData F μ P Q D φ V Y S)
    (hp : LocalRowLaw F μ P) (hq : LocalCoordinates F μ Q D g) (hc : Measurable c)
    (ht : ∀ᵐ ω ∂μ, ∃ a : E, a ≠ 0 ∧ c ω-S ω 1=a*c (F.time.pos ω) ∧
      ∀ j, S ω (1+j)-S ω 1=a*S (F.time.pos ω) j) :
    ∀ᵐ ω ∂μ, ∀ j, c ω ≠ S ω j := by
  let A := fun j => {ω | active (P ω) j ∧ c ω = S ω j}
  have hm (j : ℤ) : MeasurableSet (A j) :=
    (active_set hp.source j).inter (measurableSet_eq_fun hc (hd.measurableS j))
  have he (j : ℤ) : ∀ᵐ ω ∂μ, F.time.pos ω ∈ A j ↔ ω ∈ A (j+1) := by
    filter_upwards [hp.shift 1 0,ht] with ω hs ha
    obtain ⟨a,ha,hc',hj⟩ := ha
    simp only [Flow.root,F.space.zero] at hs
    rw [add_comm j 1]
    apply and_congr (hs.labels j)
    rw [←mul_right_inj' ha,←hc',←hj,sub_left_inj]
  have hb : ∀ᵐ ω ∂μ, BddAbove {j | ω ∈ A j} := by
    filter_upwards [hp.contacts,hq.fibers,hq.nonzero,hd.projective] with ω hw hu hn hs
    apply Set.Finite.bddAbove
    apply hu {j | ω ∈ A j} (fun j hj => (hw j).mp hj.1)
    rintro i ⟨_,hci⟩ j ⟨_,hcj⟩
    exact (hs.ray_iff hn i j).mp (hci.symm.trans hcj)
  have he' := stationary_hits_empty (hp.stationary.time 1) hm he hb
  filter_upwards [he',hq.total,hp.contacts,hd.projective,hq.nonzero] with ω hw hf hj hs hn j
  obtain ⟨k,i,l,hk,hy⟩ := hf j
  have hz := (hs.ray_iff hn j k).mpr (by rw [hy];exact .refl _)
  exact fun hh => hw k ⟨(hj k).mpr ⟨_,_,hk⟩,hh.trans hz⟩

end Directions.BandGap.Lift
