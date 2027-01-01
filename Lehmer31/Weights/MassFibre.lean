/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Weights.MassBits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

/-! The defect controls the largest atom, uniformly for every word length. -/

theorem card_bits (n : ℕ) : (univ : Finset (Bits n)).card = 2^n := by
  simp [Bits]

namespace Expansion

variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℝ} (D : Expansion V m)
variable {n : ℕ}

def sample (u : V) (b : Bits n) : V := binarySum (fun i => (D.T^i.val) u) b

theorem preimage (n : ℕ) : ∃ u, (D.T^(n-1)) u=D.w := by
  obtain ⟨u,hu⟩ := D.onto.iterate (n-1) D.w
  exact ⟨u,by rw [pow_apply_eq_iterate,hu]⟩

theorem sum_decay (hm : 1<m) (u : V) (hu : (D.T^(n-1)) u=D.w) (v : V)
    (j : ℕ) (hj : j ≤ n) :
    (∑ b : Bits n, D.weight ((D.T^j) (D.sample u b - v))) ≤ (2:ℝ)^n * rate m ^ j := by
  induction j with
  | zero =>
    calc
      _ ≤ ∑ _b : Bits n, (1:ℝ) := sum_le_sum fun b _ => D.weight_le hm _
      _ = _ := by rw [sum_const,card_bits,nsmul_eq_mul];norm_num
  | succ j ih =>
    let i : Fin n := ⟨n-1-j,by omega⟩
    let f := fun b : Bits n => (D.T^j) (D.sample u b-v)
    have hf (b : Bits n) (hb : b i=false) : f (flip i b) = f b + D.w := by
      have hij : j+i.val=n-1 := by dsimp [i];omega
      dsimp only [f,sample]
      rw [flip_sum _ i b hb,add_sub_right_comm,map_add,← mul_apply_eq_comp,← pow_add,hij,hu]
    calc
      _ = ∑ b, D.weight (D.T (f b)) := by simp only [f,pow_succ',mul_apply_eq_comp]
      _ ≤ rate m * (∑ b, D.weight (f b)) := D.sum_step f hf hm
      _ ≤ rate m * (2^n * rate m ^ j) := mul_le_mul_of_nonneg_left (ih (by omega)) (rate_pos m).le
      _ = _ := by rw [pow_succ' (rate m)];ring

theorem fibre_bound (hm : 1<m) (u : V) (hu : (D.T^(n-1)) u=D.w) (v : V) :
    ((univ.filter fun b : Bits n => D.sample u b = v).card : ℝ) ≤ (2:ℝ)^n * rate m ^ n := by
  refine le_trans ?_ (D.sum_decay hm u hu v n le_rfl)
  rw [← sum_boole]
  refine sum_le_sum fun b _ => ?_
  split
  · next h => rw [h,sub_self,map_zero,D.weight_origin]
  · exact (D.weight_pos _).le

end Expansion

end MeasureGrowth

end Directions.Critical
