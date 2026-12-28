module

public import Directions.Reduction.JamisonHermite

/-!
# The cubic moment against an arbitrary set of tracks
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bary

open scoped Classical
open Wiring Jet Polynomial
variable {P S A T : Finset ℂ} {x y z p q a b : ℂ} {t u d : ℝ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

def factor (S : Finset ℂ) (x : ℂ) := ∏ y ∈ S, (track x-track y)

def mix (P S : Finset ℂ) (j : ℕ) :=
  ∑ x ∈ P, (track x)^j * factor S x * (Jet.weight P x)^3

def total (S : Finset ℂ) := ∑ y ∈ S, track y

def activeSet (P : Finset ℂ) (t : ℝ) := P \ vacancy P t

theorem active_iff (hp : Regular P) :
    x ∈ activeSet P t ↔ x ∈ P ∧ (Jet.weight P x).eval t ≠ 0 := by
  unfold activeSet vacancy
  rw [mem_sdiff,mem_filter]
  by_cases hx : x ∈ P
  · rw [ne_eq,weight_root hp hx];simp [hx]
  simp [hx]

theorem factor_zero (hx : x ∈ S) : factor S x = 0 :=
  prod_eq_zero hx (sub_self _)

theorem empty (P : Finset ℂ) (j : ℕ) : mix P ∅ j = moment P 3 j := by
  simp [mix,factor,moment]

theorem next (P : Finset ℂ) (ha : a ∉ S) (j : ℕ) :
    mix P (insert a S) j = mix P S (j+1) - track a * mix P S j := by
  rw [mix,mix,mix,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [factor,prod_insert ha,factor,pow_succ];ring

theorem factor_degree (S : Finset ℂ) (x : ℂ) :
    (factor S x).natDegree ≤ S.card := by
  apply (natDegree_prod_le ..).trans
  apply le_trans (b:=∑ _y ∈ S, (1:ℕ)) _ (by simp)
  apply sum_le_sum
  exact fun y _ => (natDegree_sub_le ..).trans (max_le (track_deg x) (track_deg y))

theorem bound (hp : Regular P) (S : Finset ℂ) (j : ℕ) :
    (mix P S j).natDegree ≤ j + S.card + deficit P*3 := by
  apply natDegree_sum_le_of_forall_le
  intro x hx
  apply natDegree_mul_le.trans
  rw [natDegree_pow,weight_degree hp hx,mul_comm 3]
  apply Nat.add_le_add_right
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left j (track_deg x)) (factor_degree S x)

theorem on_nodes (hp : Regular P) (ht : t ∈ slopeSet P) (S : Finset ℂ) (j : ℕ) :
    (mix P S j).eval t = 0 := by
  induction S using Finset.induction_on generalizing j with
  | empty => rw [empty];exact odd_node hp ht (by decide) _
  | @insert a S ha ih =>
    rw [next _ ha,eval_sub,eval_mul,ih,ih,mul_zero,sub_zero]

end Bary

end Directions
