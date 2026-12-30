/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalRays

/-!
# An auxiliary particle avoids both base lines

The construction permits a target on the line of the first two particles.
Each forbidden line contains only finitely many other particles.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift.Projective

open Rank

def distant (i : ℤ) (n : ℕ) : ℤ := ↑(i.natAbs+n+2)

def usable (p : Profile) (i m : ℤ) :=
  p.T (p.grid.hit 0 m) ≠ p.T (p.grid.hit 1 m) ∧
  p.T (p.grid.hit 0 i) ≠ p.T (p.grid.hit m i)

def attempt (p : Profile) (i : ℤ) (n : ℕ) :=
  usable p i (distant i n) ∨ ¬∃ k, usable p i (distant i k)

theorem distant_ne (i : ℤ) (n : ℕ) :
    0 ≠ distant i n ∧ 1 ≠ distant i n ∧ distant i n ≠ i := by
  unfold distant
  omega

theorem available_aux (p : Profile) (i : ℤ) : ∃ n, attempt p i n := by
  by_cases h : ∃ k, usable p i (distant i k)
  · exact ⟨h.choose,Or.inl h.choose_spec⟩
  exact ⟨0,Or.inr h⟩

def ticket (p : Profile) (i : ℤ) := Nat.find (available_aux p i)

def bridge (p : Profile) (i : ℤ) := distant i (ticket p i)

variable {p : Profile} {i : ℤ}

theorem bridge_ne (p : Profile) (i : ℤ) :
    0 ≠ bridge p i ∧ 1 ≠ bridge p i ∧ bridge p i ≠ i := distant_ne _ _

theorem Valid.usable_bridge (h : Valid p) (hi : 0 ≠ i) : usable p i (bridge p i) := by
  apply (Nat.find_spec (available_aux p i)).resolve_right
  apply not_not.mpr
  have h₀ : (0:ℤ) ≠ 1 := by decide
  have ht : Tendsto (distant i) atTop cofinite := by
    apply Tendsto.mono_right _ atTop_le_cofinite
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop a.natAbs] with n hn
    unfold distant
    omega
  obtain ⟨n,⟨h₁,h₂,hd⟩,_,h₃,hd'⟩ := (ht.eventually
    ((h.input.third h₀).and (h.input.third hi))).exists
  refine ⟨n,?_,?_⟩
  · rw [← h.input.sec h₁,← h.input.sec h₂]
    exact h.input.different_at hd
  rw [← h.input.sec hi,← h.input.sec h₃.symm]
  apply h.input.different_at
  rw [Tail.det_swap]
  exact neg_ne_zero.mpr hd'

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Profile}

theorem measurable_ticket (h : Source μ P) (hi : 0 ≠ i) :
    Measurable (fun ω => ticket (P ω) i) := by
  have ht (j : ℤ) : Measurable (fun ω => (P ω).T j) := h.ratios.clock j
  have hh {a b : ℤ} (he : a ≠ b) := measurable_watch
    (Y:=fun ω => (P ω).T) (h.measurable_hit he) ht
  have hm (n : ℕ) : MeasurableSet {ω | usable (P ω) i (distant i n)} := by
    obtain ⟨ha,hb,hc⟩ := distant_ne i n
    exact (measurableSet_eq_fun (hh ha) (hh hb)).compl.inter
      (measurableSet_eq_fun (hh hi) (hh hc)).compl
  have hn : MeasurableSet {ω | ∃ k, usable (P ω) i (distant i k)} := Tail.some_set hm
  exact Measurable.find (f:=fun n _ => n) (p:=fun n ω => attempt (P ω) i n)
    (fun _ => measurable_const) (fun n => (hm n).union hn.compl) (fun ω => available_aux _ _)

end Directions.BandGap.Lift.Projective
