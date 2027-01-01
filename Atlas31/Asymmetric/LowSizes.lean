/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowArms

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ShortAsym

open Complex

variable {t a : ℝ}

theorem tri_good (ht : 1<t) : NoOpp (tri t) := by
  intro x hx c hc he
  simp only [tri,mem_insert,mem_singleton] at hx he
  rcases hx with rfl|rfl|rfl <;> rcases he with he|he|he <;>
    have hr := congrArg Complex.re he <;>
    have hi := congrArg Complex.im he <;>
    simp [hc.ne] at hr hi <;> nlinarith

theorem thorn_good (ht : 1<t) : NoOpp (thorn t) := by
  intro x hx c hc he
  simp only [thorn,mem_insert,mem_singleton] at hx he
  rcases hx with rfl|rfl|rfl|rfl <;> rcases he with he|he|he|he <;>
    have hr := congrArg Complex.re he <;>
    have hi := congrArg Complex.im he <;>
    simp [hc.ne] at hr hi <;> nlinarith

theorem pent_good (ha : 1<a) : NoOpp (pent a) := by
  intro x hx c hc he
  simp only [pent,mem_insert,mem_singleton] at hx he
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases he with he|he|he|he|he <;>
    have hr := congrArg Complex.re he <;>
    have hi := congrArg Complex.im he <;>
    simp [hc.ne] at hr hi <;> nlinarith

theorem tri_card (_ht : 1<t) : (tri t).card = 3 := by
  rw [tri,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  all_goals
    simp [Complex.ext_iff]
  intro h
  linarith

theorem thorn_card (ht : 1<t) : (thorn t).card = 4 := by
  rw [thorn,card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  all_goals
    simp [Complex.ext_iff]
  all_goals repeat' first | intro h | linarith

theorem pent_card (ha : 1<a) : (pent a).card = 5 := by
  rw [pent,card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
    card_insert_of_notMem,card_singleton]
  all_goals
    simp [Complex.ext_iff]
  all_goals repeat' first | constructor | intro h | linarith

theorem triangle_card (ht : 1<t) : (triangle t).card = 7 := by
  rw [triangle,(tri_good ht).card (zero_lt_one.trans ht),tri_card ht]

theorem spike_card (ht : 1<t) : (spike t).card = 9 := by
  rw [spike,(thorn_good ht).card (zero_lt_one.trans ht),thorn_card ht]

theorem pentagram_card (ha : 1<a) : (pentagram a).card = 11 := by
  rw [pentagram,(pent_good ha).card (show 0<a+1 by linarith),pent_card ha]

end ShortAsym

end Directions.Critical
