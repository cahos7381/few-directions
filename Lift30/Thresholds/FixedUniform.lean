/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedRound
/-!
# One periodic formula for the minimum over all degree budgets
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {M : ℕ} {F : Arithmetic.Stair.Class}

theorem affordable_field :
    Affordable d n s ↔ ∃ K : IntermediateField ℚ ℝ, ∃ _ : FiniteDimensional ℚ K,
      Module.finrank ℚ K≤d ∧ Possible K n s := by
  constructor
  · rintro ⟨t,⟨ht,hu⟩,hs⟩
    obtain ⟨K,hK,ha,hφ⟩ := least_trace_field ht
    exact ⟨K,hK,by omega,possible_iff.mpr ⟨t,ha,hs⟩⟩
  rintro ⟨K,hK,hk,hs⟩
  obtain ⟨t,ha,hh⟩ := possible_iff.mp hs
  exact ⟨t,admissible_eligible hk ha,hh⟩

theorem budget_envelope (n : ℕ) (hd : 0<d) :
    IsGreatest {s | ∃ K : IntermediateField ℚ ℝ, ∃ _ : FiniteDimensional ℚ K,
      Module.finrank ℚ K≤d ∧ s=best K n} (budgetSaving d n) := by
  have hb (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (hk : Module.finrank ℚ K≤d) :
      best K n≤budgetSaving d n :=
    (affordable_field.mpr ⟨K,inferInstance,hk,best_possible K n⟩).le_saving
  obtain ⟨K,hK,hk,hs⟩ := affordable_field.mp (saving_affordable n hd)
  refine ⟨⟨K,hK,hk,le_antisymm hs.le_best (hb K hk)⟩,?_⟩
  rintro _ ⟨L,hL,hl,rfl⟩
  exact hb L hl

theorem budget_attain (hn : 3≤n) (hd : 0<d) :
    ∃ m, HasCount EllipseCount n m d ∧ m+budgetSaving d n=2*n := by
  obtain ⟨K,hK,hk,he⟩ := (budget_envelope n hd).1
  obtain ⟨P,hp,hm⟩ := field_attain K hn
  exact ⟨_,⟨K,hK,hk,P,hp,rfl⟩,by rw [he,hm]⟩

/-- The lower bound is simultaneous in the degree and the sample size. -/
def UniformBound (n : ℕ) : Prop :=
  ∀ d m, HasCount FrameCount n m d → 2*n≤m+budgetSaving d n

theorem Five.uniform_bound (h : Five) :
    ∃ N : ℕ, ∀ n, N≤n → UniformBound n := by
  obtain ⟨N,hN⟩ := h.spectrum
  obtain ⟨L,hL⟩ := h.bounded_counts
  refine ⟨max N (max L 1000),?_⟩
  intro n hn d m hf
  have hd : 0<d := by
    obtain ⟨K,hK,hk,_⟩ := hf
    exact lt_of_lt_of_le Module.finrank_pos hk
  have h₃ := (three_affordable n hd).le_saving
  by_cases hs : m+3≤2*n
  · by_cases hb : cap d+2<n
    · have ha := (hL n m (2*n-m) (by omega) (by omega) (by omega) d hb).1.mp hf
      have := ha.le_saving
      omega
    have h₇ := preperiod_seven (by omega : 1000≤n) hd (by omega)
    by_cases hm : m+7≤2*n
    · obtain ⟨K,hK,hk,hf⟩ := hf
      rcases (hN n m (by omega) (by omega) K).1.mp hf with ha | ⟨h₆,_⟩
      · obtain ⟨t,ht,hu⟩ := Stair.possible ha le_rfl
        exact saving_bound (by omega) hm ht (by omega)
      omega
    omega
  omega

def InsideFrame (F : Arithmetic.Stair.Class) : Prop :=
  ∀ ⦃K : IntermediateField ℚ ℝ⦄ ⦃n m⦄, F K n m → FrameCount K n m

theorem insideConvex : InsideFrame ConvexCount := by
  rintro K n m ⟨P,hc,hg,hp,_,hm⟩
  exact ⟨P,hc,no_three_iff.mpr hg,of_coordinates hp,(card_slopes P).trans hm⟩

theorem UniformBound.minimum (h : UniformBound n) (hn : 3≤n) (hd : 0<d)
    (hi : Includes F) (hf : InsideFrame F) :
    IsLeast {m | HasCount F n m d} (2*n-budgetSaving d n) := by
  obtain ⟨m,⟨K,hK,hk,he⟩,hm⟩ := budget_attain hn hd
  constructor
  · exact ⟨K,hK,hk,by rw [show 2*n-budgetSaving d n=m by omega];exact hi he⟩
  rintro k ⟨L,hL,hl,hk⟩
  have := h d k ⟨L,hL,hl,hf hk⟩
  omega

theorem Five.uniform_minimum (h : Five) :
    ∃ N : ℕ, ∀ n, N≤n → ∀ d, 0<d →
      IsLeast {m | HasCount FrameCount n m d} (2*n-budgetSaving d n) ∧
      IsLeast {m | HasCount FieldCount n m d} (2*n-budgetSaving d n) ∧
      IsLeast {m | HasCount ConvexCount n m d} (2*n-budgetSaving d n) ∧
      IsLeast {m | HasCount EllipseCount n m d} (2*n-budgetSaving d n) := by
  obtain ⟨N,hN⟩ := h.uniform_bound
  refine ⟨max N 3,?_⟩
  intro n hn d hd
  have hu := hN n (by omega)
  exact ⟨hu.minimum (by omega) hd inclFrame (fun {_ _ _} h => h),
    hu.minimum (by omega) hd inclField (fun {_ _ _} h => h.frame),
    hu.minimum (by omega) hd inclConvex insideConvex,
    hu.minimum (by omega) hd (fun {_ _ _} h => h) (fun {_ _ _} h => h.field.frame)⟩

end Directions.BandGap.Lift.Drop

