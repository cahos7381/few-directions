/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNLattice
public import Mixed31.Boundary.MNTransport

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Simultaneous affine moves. The absolute change costs at most
two endpoint gains for each translation direction. -/

open Real
open Label (Grid mono unit corner)
variable {d r C L e m c D H : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A T : Finset ℂ}
  {K : IntermediateField ℚ ℂ} {u : ℂ} {ρ σ R : ℝ}

namespace LatticeFrame

variable (h : LatticeFrame B K u q v A C L e)

def move (i : B) (x : ℂ) := mono (factors u q) i.val*x+h.offset i

theorem move_inj (hu : u≠0) (i : B) : Function.Injective (h.move i) :=
  fun _ _ he => mul_left_cancel₀ (mono_nonzero hu h.independent _) (add_right_cancel he)

theorem move_diff (i : B) (y x : ℂ) : h.move i y-h.move i x=mono (factors u q) i.val*(y-x) := by
  rw [move,move,add_sub_add_right_eq_sub,mul_sub]

theorem change (hT : Cover K u ρ D c m T) (hu : u≠0) (i : B) (n : Grid (d+1)) :
    (∑ x∈A, |score hT.S u m q v h.target (n+i.val) (h.move i x)-score hT.S u m q v A n x|) ≤
      2*(D:ℝ)*r*e := by
  have hv (j : Fin r) := gain_transport hT (h.move_inj hu i) (h.move_diff i)
    (mono_nonzero hu h.independent _) (h.into i) (mono (factors u q) n*v j)
  have hh : (h.target.card:ℝ)-A.card ≤ e := by
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast h.bound
  simp only [score,mono_plus hu h.independent n i.val,mul_assoc,←sum_sub_distrib]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun j _ => (hv j).trans
    (mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤2*D by positivity))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

include h in
theorem close (hm : 0<m) (n : Grid (d+1)) :
    Action A ((d+1)*m*(L*e)) (mono (factors u q) (n-corner m n)) := by
  let s : Fin (d+1) → Fin (m+1) := fun i => ⟨(n i % m).toNat,by
    have := Int.emod_lt_of_pos (n i) (show 0<(m:ℤ) by positivity)
    omega⟩
  have he : mono (factors u q) (n-corner m n)=Dimension.word (factors u q) s := by
    refine prod_congr rfl fun i _ => ?_
    rw [←zpow_natCast]
    congr 1
    simp only [Pi.sub_apply,corner,Label.outer,Label.part,←Int.emod_def,s]
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))).symm
  rw [he]
  exact Dimension.word_action h.cheap s

end LatticeFrame

end Directions.Critical.ComplexGap.Mixed.Neigh
