/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Entropy.MixedLattice

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed

/-! Simultaneous affine moves. The absolute change costs at most
two endpoint gains for each translation direction. -/

open Real
open Label (Grid mono unit corner)
variable {d r b C L e m : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ}

namespace LatticeFrame

variable (h : LatticeFrame B b q v A C L e)

def move (i : B) (x : ℂ) := mono (factors b q) i.val*x+h.offset i

theorem move_inj (hb : 2≤b) (i : B) : Function.Injective (h.move i) :=
  fun _ _ he => mul_left_cancel₀ (mono_nonzero hb h.independent _) (add_right_cancel he)

theorem move_diff (i : B) (y x : ℂ) : h.move i y-h.move i x=mono (factors b q) i.val*(y-x) := by
  rw [move,move,add_sub_add_right_eq_sub,mul_sub]

theorem change (hb : 2≤b) (m : ℕ) (i : B) (n : Grid (d+1)) :
    (∑ x∈A, |info b m q v h.target (n+i.val) (h.move i x)-info b m q v A n x|) ≤
      2*(r:ℝ)*e := by
  have hu (j : Fin r) := block_transport (h.move_inj hb i) (h.move_diff i)
    (mono_nonzero hb h.independent _) (h.into i) b m (mono (factors b q) n*v j)
  have hh : (h.target.card:ℝ)-A.card ≤ e := by
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast h.bound
  simp only [info,mono_plus hb h.independent n i.val,mul_assoc,←sum_sub_distrib]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun j _ => (hu j).trans
    (mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤2 by norm_num))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

include h in
theorem close (hm : 0<m) (n : Grid (d+1)) :
    Action A ((d+1)*m*(L*e)) (mono (factors b q) (n-corner m n)) := by
  let s : Fin (d+1) → Fin (m+1) := fun i => ⟨(n i % m).toNat,by
    have := Int.emod_lt_of_pos (n i) (show 0<(m:ℤ) by positivity)
    omega⟩
  have he : mono (factors b q) (n-corner m n)=Dimension.word (factors b q) s := by
    refine prod_congr rfl fun i _ => ?_
    rw [←zpow_natCast]
    congr 1
    simp only [Pi.sub_apply,corner,Label.outer,Label.part,←Int.emod_def,s]
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))).symm
  rw [he]
  exact Dimension.word_action h.cheap s

include h in
theorem integer_action : Action A ((L+1)*e) (b:ℂ) := by
  have hu := h.cheap 0
  rw [factors,Fin.cons_zero] at hu
  obtain ⟨a,ha,hf⟩ := hu
  exact ⟨a,ha,hf.mono (Nat.mul_le_mul_right e (by omega))⟩

include h in
theorem translated (hm : 0<m) (n : Grid (d+1)) (j : Fin r) :
    Step A ((C+2*((d+1)*m))*((L+1)*e)) (mono (factors b q) (n-corner m n)*v j) := by
  refine ((h.close hm n).scale (h.step j)).mono ?_
  rw [add_mul C,mul_assoc 2]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left C (by rw [add_mul,one_mul];omega))
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))))

end LatticeFrame

end Directions.Critical.ComplexGap.Mixed
