/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLCost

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

/-- Restrict to the union of blocks below the common target. Every fibre
inside a block is unchanged by this restriction. -/
theorem deficit_cover {w : Fin r → ℂ} (hw : LinearIndependent ℚ w)
    {H : Submodule ℚ ℂ} (hh : ∀ i, w i ∈ H) (A : Finset ℂ) (ρ : ℝ) :
    (∑ x∈A, max ((r:ℝ)*ρ-log (size A H.toAddSubgroup x)) 0) ≤
      ∑ i, ∑ x∈A, max (ρ-log (size A (line (w i)) x)) 0 := by
  let P := fun x => log (size A H.toAddSubgroup x) < r*ρ
  let D := A.filter P
  have hs : D ⊆ A := filter_subset _ _
  have he {J : AddSubgroup ℂ} (hj : J ≤ H.toAddSubgroup) {x : ℂ} (hx : x ∈ D) :
      size D J x = size A J x := by
    suffices cell D J x = cell A J x by rw [size, size, this]
    ext z
    rw [member, member]
    refine ⟨fun h => ⟨hs h.1,h.2⟩,fun h => ⟨mem_filter.mpr ⟨h.1,?_⟩,h.2⟩⟩
    unfold P size
    rw [same_cell A (hj h.2)]
    exact (mem_filter.mp hx).2
  have h₁ : (∑ x∈A, max ((r:ℝ)*ρ-log (size A H.toAddSubgroup x)) 0) =
      (D.card:ℝ)*(r*ρ)-entropy D H.toAddSubgroup := by
    rw [← nsmul_eq_mul D.card, ← sum_const, entropy, ← sum_sub_distrib]
    rw [← sum_subset hs (f := fun x => max ((r:ℝ)*ρ-log (size A H.toAddSubgroup x)) 0)
      (fun x hx hn => max_eq_right (sub_nonpos.mpr
        (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hx,h⟩))))]
    exact sum_congr rfl fun x hx => by
      rw [he le_rfl hx, max_eq_left (sub_nonneg.mpr (le_of_lt (mem_filter.mp hx).2))]
  have h₂ : (D.card:ℝ)*(r*ρ) = ∑ _i : Fin r, (D.card:ℝ)*ρ := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [h₁,h₂]
  refine (sub_le_sub_left (sum_line_le hw hh D) _).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi : line (w i) ≤ H.toAddSubgroup := (Submodule.toAddSubgroup_le _ _).mpr
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (hh i))
  rw [← nsmul_eq_mul D.card, ← sum_const, entropy, ← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_right _ _))
  exact sum_le_sum fun x hx => by rw [he hi hx]; exact le_max_left _ _

variable (h : Twisted B q v A C L e)

include h in
theorem Twisted.local_deficit (hm : 0 < m) (n : Grid d) (hρ : 0 ≤ ρ) :
    (∑ x∈A, max ((r:ℝ)*ρ-score q v A (n-corner m n) x) 0) ≤
      (r:ℝ)*(C*exp ρ + ρ*d*m*L)*e := by
  obtain ⟨σ, hs, hact⟩ := h.close hm n
  let z := n-corner m n
  let a := σ*mono q z
  let w := fun i => a*v i
  have ha : a ≠ 0 := mul_ne_zero hs.1 (mono_ne h.independent _)
  have hw : LinearIndependent ℚ w :=
    (h.vectors.restrict_scalars' ℚ).map' (LinearMap.mulLeft ℚ a)
      (LinearMap.ker_eq_bot.mpr fun _ _ hh => mul_left_cancel₀ ha hh)
  let H := Submodule.span ℚ (Set.range fun i => mono q z * v i)
  have hh : ∀ i, w i ∈ H := by
    intro i
    change (σ*mono q z)*v i ∈ block q v z
    rw [mul_comm σ, mul_assoc, block_mul h.independent, hs.2]
    exact Submodule.subset_span (Set.mem_range_self i)
  apply (deficit_cover hw hh A ρ).trans
  refine (sum_le_sum fun j _ =>
    action_deficit hact (h.vectors.ne_zero j) (h.step j) hρ).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Label.General

end ComplexGap


end Directions.Critical
