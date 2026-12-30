/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalSpaceLift
public import Lift30.Local.LocalChartData
public import Lift30.Local.LocalSpecialize

/-!
# Choosing exact spatially invariant coefficients for the local clock
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift

open Rank

namespace ClockStep

variable {E : Type} [NormedField E]

def candidate (s : ℤ → E) (n : ℕ) :=
  s (Denumerable.ofNat ℤ n) ≠ 0 ∨ ∀ j, s j = 0

theorem available (s : ℤ → E) : ∃ n, candidate s n := by
  by_cases h : ∀ j, s j = 0
  · exact ⟨0,Or.inr h⟩
  obtain ⟨j,hj⟩ := not_forall.mp h
  exact ⟨Encodable.encode j,Or.inl (by rwa [Denumerable.ofNat_encode])⟩

def pick (s : ℤ → E) := Denumerable.ofNat ℤ (Nat.find (available s))

def raw (s t : ℤ → E) := (s (1+pick t)-s 1)/t (pick t)

def rate (s t : ℤ → E) := if raw s t = 0 then 1 else raw s t

theorem nonzero (s t : ℤ → E) : rate s t ≠ 0 := by
  unfold rate
  split
  · exact one_ne_zero
  assumption

theorem step {s t : ℤ → E} {a : E} (ha : a ≠ 0)
    (he : ∀ j, s (1+j)-s 1 = a*t j) (j : ℤ) :
    s (1+j)-s 1 = rate s t*t j := by
  rw [he]
  rcases Nat.find_spec (available t) with hh|hh
  · have hr : raw s t = a := by
      rw [raw,he,mul_div_cancel_right₀ _ (show t (pick t) ≠ 0 from hh)]
    rw [rate,hr,ite_eq_right ha]
  rw [hh,mul_zero,mul_zero]

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] [ProperSpace E] [BorelSpace E]
    {s t : Ω → ℤ → E}

theorem measurable_rate (hs : ∀ j, Measurable (fun ω => s ω j))
    (ht : ∀ j, Measurable (fun ω => t ω j)) :
    Measurable (fun ω => rate (s ω) (t ω)) := by
  have hm (j : ℤ) : MeasurableSet {ω | t ω j = 0} :=
    measurableSet_eq_fun (ht _) measurable_const
  have hp : Measurable (fun ω => pick (t ω)) :=
    Measurable.find (f:=fun n _ => Denumerable.ofNat ℤ n)
      (p:=fun n ω => candidate (t ω) n) (fun _ => measurable_const)
      (fun _ => (hm _).compl.union (Tail.all_set hm)) (fun ω => available (t ω))
  have hr : Measurable (fun ω => raw (s ω) (t ω)) :=
    ((measurable_watch (Y:=s) (measurable_const.add hp) hs).sub (hs 1)).div
      (measurable_watch (Y:=t) hp ht)
  exact Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const hr

end ClockStep

variable {Ω K E : Type} [MeasurableSpace Ω] [Field K] [NormedField E]
    [MeasurableSpace E] [ProperSpace E] [BorelSpace E]
    {φ : K →+* E} {μ : Measure Ω} {F : Flow Ω} {P : Ω → Profile}
    {Q D : Ω → ℤ → K × K} {V Y S : Ω → ℤ → E}

theorem LocalChartData.clock_step (hd : LocalChartData F μ P Q D φ V Y S)
    (hp : LocalRowLaw F μ P) :
    ∃ a b : Ω → E, Measurable a ∧ Measurable b ∧ (∀ ω, a ω ≠ 0) ∧
      (∀ k ω, a (F.space.move k ω) = a ω ∧ b (F.space.move k ω) = b ω) ∧
      ∀ᵐ ω ∂μ, b ω = S ω 1 ∧ ∀ j, S ω (1+j) - S ω 1 = a ω * S (F.time.pos ω) j := by
  have hS : Measurable S := Measurable.of_eval hd.measurableS
  obtain ⟨s,hm,hi,he⟩ := space_version hp.stationary hS hd.spatial 0
  have hs (j : ℤ) : Measurable (fun ω => s ω j) := (measurable_pi_apply _).comp hm
  refine ⟨fun ω => ClockStep.rate (s ω) (s (F.time.pos ω)),fun ω => s ω 1,
    ClockStep.measurable_rate hs (fun j => (hs j).comp (hp.stationary.time 1).measurable),
    hs 1,fun _ => ClockStep.nonzero _ _,?_,?_⟩
  · intro k ω
    have hw : F.time.pos (F.space.move k ω) = F.space.move k (F.time.pos ω) := F.comm _ _ _
    simp only [hi,hw,and_self]
  filter_upwards [he,(hp.stationary.time 1).quasiMeasurePreserving.ae he,hd.recenter 1]
    with ω hw hv hr
  obtain ⟨a,ha,he'⟩ := hr
  have hv' : s (F.time.pos ω) = S (F.time.pos ω) := hv
  rw [hw,hv']
  exact ⟨rfl,ClockStep.step ha he'⟩

end Directions.BandGap.Lift
