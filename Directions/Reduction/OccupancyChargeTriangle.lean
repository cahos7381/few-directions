module

public import Directions.Reduction.OccupancyMedian

/-!
# Lower bounds for the charge received by a point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

variable {w M : ℂ → ℕ} {r t : ℕ}

theorem pay_once (w : ℂ → ℕ) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hx : x ∈ V) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    w x ≤ ∑ d∈codes V, pay V w a b c d x := by
  obtain ⟨d,hd,he⟩ : ∃ d∈codes V, pay V w a b c d x = w x := by
    rcases three_signs (turn x a b) (turn x b c) (turn x c a) with h|h|h
    · refine ⟨_,code_sub_mem hb hx hxb.symm,?_⟩
      rw [pay_rotate]
      apply (pay_at w hb hx hxb.symm ?_).1
      rw [reverse x b a,mul_neg,mul_comm]
      exact neg_nonpos.mpr h
    · refine ⟨_,code_sub_mem hc hx hxc.symm,?_⟩
      rw [pay_rotate,pay_rotate]
      apply (pay_at w hc hx hxc.symm ?_).1
      rw [reverse x c b,mul_neg,mul_comm]
      exact neg_nonpos.mpr h
    refine ⟨_,code_sub_mem ha hx hxa.symm,?_⟩
    apply (pay_at w ha hx hxa.symm ?_).1
    rw [reverse x a c,mul_neg,mul_comm]
    exact neg_nonpos.mpr h
  exact he.ge.trans (single_le_sum (f:=fun e => pay V w a b c e x) (fun _ _ => Nat.zero_le _) hd)

theorem pay_twice (w : ℂ → ℕ) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : a ≠ b) (hac : a ≠ c) (ht : turn a b c ≠ 0) :
    w a + w a ≤ ∑ d∈codes V, pay V w a b c d a := by
  have hn : code (a-b) ≠ code (c-a) := by
    rw [code_sub_swap a b,Ne,code_eq_iff_det (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm)]
    exact ht
  have hh : ({code (a-b),code (c-a)} : Finset ℂ) ⊆ codes V :=
    insert_subset (code_sub_mem ha hb hab) (singleton_subset_iff.mpr (code_sub_mem hc ha hac.symm))
  refine le_trans ?_ (sum_le_sum_of_subset hh)
  rw [sum_pair hn,(pay_edge w c ha hb hab).2,pay_rotate,pay_rotate,(pay_edge w b hc ha hac.symm).1]

theorem turn_rotate (a b c : ℂ) : turn a b c = turn b c a := by
  simp only [turn,det,sub_re,sub_im]
  ring

theorem pay_point (w : ℂ → ℕ) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : turn a b c ≠ 0) (hx : x∈V) :
    w x + (if x ∈ ({a,b,c} : Finset ℂ) then w x else 0) ≤
      ∑ d∈codes V, pay V w a b c d x := by
  by_cases hm : x ∈ ({a,b,c} : Finset ℂ)
  · rw [ite_eq_left hm]
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact pay_twice w ha hb hc hab hac ht
    · simp_rw [pay_rotate V w a x c]
      rw [turn_rotate] at ht
      exact pay_twice w hb hc ha hbc hab.symm ht
    simp_rw [pay_rotate V w a b x,pay_rotate V w b x a]
    rw [turn_rotate,turn_rotate] at ht
    exact pay_twice w hc ha hb hac.symm hbc.symm ht
  rw [ite_eq_right hm,add_zero]
  simp only [mem_insert,mem_singleton,not_or] at hm
  exact pay_once w ha hb hc hx hm.1 hm.2.1 hm.2.2

end Occupancy
end Directions
