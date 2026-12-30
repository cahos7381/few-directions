module

public import Lift30.Background.Orders.SightCompute

/-!
# Double counting the triples and their targets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

def count (P : Finset ℂ) (h : ℕ) (a b c z : ℂ) : ℕ :=
  if z ∈ total P h a b c then 1 else 0

theorem count_at (hz : z∈P) (h : ℕ) :
    tally (neighbors P h z) z = ∑ a∈P, ∑ b∈P, ∑ c∈P, count P h a b c z := by
  let Q := neighbors P h z
  have hs : Q ⊆ P := filter_subset ..
  have hf : P.filter (fun x => x ∈ Q) = Q := filter_mem_eq_inter.trans
    (inter_eq_right.mpr hs)
  unfold tally
  change (∑ a∈Q, ∑ b∈Q, ∑ c∈Q, readout a b c z) = _
  conv_lhs => rw [←hf]
  simp only [sum_filter,ite_sum_zero]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc => ?_
  by_cases h₁ : a ∈ Q <;> by_cases h₂ : b ∈ Q <;> by_cases h₃ : c ∈ Q <;>
    simp only [count,total,mem_filter,hz,readout,show neighbors P h z = Q from rfl,
      h₁,h₂,h₃,true_and,false_and,ite_true,ite_false]

theorem count_total (P : Finset ℂ) (h : ℕ) (a b c : ℂ) :
    ∑ z∈P, count P h a b c z = (total P h a b c).card := by
  have ht : total P h a b c ⊆ P := filter_subset ..
  simp only [count,sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr ht]

theorem swap_sums (P : Finset ℂ) (f : ℂ → ℂ → ℂ → ℂ → ℕ) :
    ∑ z∈P, ∑ a∈P, ∑ b∈P, ∑ c∈P, f a b c z =
      ∑ a∈P, ∑ b∈P, ∑ c∈P, ∑ z∈P, f a b c z := by
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem total_bound (hg : General P) (hh : 0<h) (ht : thin P h k) :
    ∑ z∈P, ((neighbors P h z).card-3*(k+2))^3 ≤ P.card^3 * charge := by
  have hb := sum_le_sum (s:=P) (fun z hz => (local_sum hg hh hz ht).trans_eq (count_at hz h))
  rw [swap_sums] at hb
  simp only [count_total] at hb
  refine hb.trans ?_
  have he := sum_le_sum (s:=P) fun a ha =>
    sum_le_sum (s:=P) fun b hb => sum_le_sum (s:=P) fun c hc => total_le hg hh ha hb hc
  exact he.trans (by rw [sum_const,sum_const,sum_const]; simp only [smul_eq_mul]; exact le_of_eq (by ring))

end Sight

end Directions
