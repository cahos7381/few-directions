/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLBlock

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label.General

open Fibres Real
open scoped Pointwise Topology
variable {d r C L k e m M H N : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X ℓ : ℝ}

variable (h : Twisted B q v A C L e)

theorem Twisted.image_size (b : B) (n z : Grid d) (x : ℂ) :
    size (A.image (h.move b)) (block q v (n+b.val-z)) (h.move b x) =
      size A (block q v (n-z)) x := by
  have hh (u : ℂ) : h.move b u-h.move b x ∈ block q v (n+b.val-z) ↔
      u-x ∈ block q v (n-z) := by
    rw [move, move, add_sub_add_right_eq_sub, ← mul_sub]
    exact block_transport h.independent (h.stable b) _ _ _ _
  have he : cell (A.image (h.move b)) (block q v (n+b.val-z)) (h.move b x) =
      (cell A (block q v (n-z)) x).image (h.move b) := by
    ext y
    simp only [member,mem_image]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hy⟩
      exact ⟨u,⟨hu,(hh u).mp hy⟩,rfl⟩
    rintro ⟨u,⟨hu,hy⟩,rfl⟩
    exact ⟨⟨u,hu,rfl⟩,(hh u).mpr hy⟩
  rw [size,size,he,card_image_of_injective _ (h.move_inj b)]

theorem Twisted.cost (hr : 0 < r) (b : B) (n z : Grid d) :
    (∀ x∈A, score q v A (n-z) x ≤ score q v h.target (n+b.val-z) (h.move b x)) ∧
    (∑ x∈A, (score q v h.target (n+b.val-z) (h.move b x) - score q v A (n-z) x)) ≤
      (r:ℝ)*e := by
  have hs : A.image (h.move b) ⊆ h.target := h.into b
  constructor
  · intro x hx
    apply log_le_log (size_pos _ hx)
    rw [← h.image_size b n z x]
    exact size_mono hs _ _
  have hg := log_gain hs (block q v (n+b.val-z))
  rw [card_image_of_injective _ (h.move_inj b),sum_image (h.move_inj b).injOn] at hg
  simp_rw [h.image_size b n z] at hg
  refine hg.trans ?_
  have hh : (h.target.card:ℝ)-A.card ≤ e := by
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast h.bound
  exact hh.trans (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast (show 1 ≤ r from hr)))

private theorem sum_line {w : Fin r → ℂ} (hw : LinearIndependent ℚ w)
    (A : Finset ℂ) (s : Finset (Fin r)) :
    ∑ i ∈ s, entropy A (line (w i)) ≤ entropy A (Dimension.flat w s) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact entropy_nonnegative _ _
  | @insert i s hi ih =>
    rw [sum_insert hi, add_comm]
    have he : line (w i) = Dimension.flat w {i} := by simp [line,Dimension.flat]
    rw [he]
    refine (add_le_add_left ih _).trans (chain ?_ ?_ ?_ A)
    · intro t ht hu
      have hd := hw.disjoint_span_image (s := ↑s) (t := {i})
        (Set.disjoint_singleton_right.mpr (show i ∉ (↑s : Set (Fin r)) from hi))
      apply (Submodule.mem_bot ℚ).mp
      rw [← disjoint_iff.mp hd]
      exact ⟨ht, hu⟩
    · exact Dimension.flat_mono _ (by simp)
    · exact Dimension.flat_mono _ (by simp)

theorem sum_line_le {w : Fin r → ℂ} (hw : LinearIndependent ℚ w)
    {H : Submodule ℚ ℂ} (hh : ∀ i, w i ∈ H) (A : Finset ℂ) :
    ∑ i, entropy A (line (w i)) ≤ entropy A H.toAddSubgroup := by
  have hle : Dimension.flat w (↑(univ:Finset (Fin r))) ≤ H.toAddSubgroup := by
    apply (Submodule.toAddSubgroup_le _ _).mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact hh i
  apply (sum_line hw A univ).trans
  apply sum_le_sum
  intro x hx
  apply log_le_log (size_pos _ hx)
  exact Nat.cast_le.mpr (card_le_card fun y hy =>
    member.mpr ⟨(member.mp hy).1, hle (member.mp hy).2⟩)

end Label.General

end ComplexGap


end Directions.Critical
