/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLSweep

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
variable {level : ℝ}

theorem Twisted.bad (hr : 0 < r) (hm : 0<m) (M : ℕ) (level : ℝ) :
    let U := box d (m*M)
    U.card*(A.card:ℝ) - ∑ n∈U, ((h.inputs U m level n).card:ℝ) ≤
      ((crosses (checks B U A M) (pre q v A m) (h.post m) level).card:ℝ) := by
  intro U
  unfold inputs
  rw [←bad_count]
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn Prod.fst
  rintro ⟨n,x⟩ hp
  obtain ⟨hnx,hb⟩ := mem_filter.mp hp
  obtain ⟨hn,hx⟩ := mem_product.mp hnx
  by_contra hh
  apply hb
  intro i
  ext z
  rw [gTag,gTag,mem_filter,mem_filter]
  apply and_congr_right
  intro hz
  have hle := (h.cost hr i n (corner m z)).1 x hx
  refine ⟨fun hl => hl.trans hle,fun hg => le_of_not_gt (fun hl => ?_)⟩
  have hw : ((n,x),i,part m z) ∈ checks B U A M :=
    mem_product.mpr ⟨hnx,mem_product.mpr ⟨mem_univ _,part_mem hm hz⟩⟩
  exact hh ⟨_,mem_filter.mpr ⟨hw,hl,hg⟩,rfl⟩

theorem Twisted.choose (hm : 0<m) (M : ℕ) (hr : 0<r) (hab : α<β) :
    let U := box d (m*M)
    ∃ level, (r:ℝ)*α<level ∧ level≤(r:ℝ)*β ∧
      U.card*(A.card:ℝ) - ∑ n∈U, ((h.inputs U m level n).card:ℝ) ≤
        U.card*(B.card:ℝ)*M^d*e/(β-α) := by
  intro U
  obtain ⟨h₁,h₂⟩ := h.sweep_gain hr U m M
  have hr' : 0<(r:ℝ) := by positivity
  have hh := mul_lt_mul_of_pos_left hab hr'
  obtain ⟨level,hl,hu,he⟩ := threshold h₁ hh
  refine ⟨level,hl,hu,((h.bad hr hm M level).trans he).trans ?_⟩
  refine (div_le_div_of_nonneg_right h₂ (sub_nonneg.mpr hh.le)).trans_eq ?_
  rw [←mul_sub]
  field_simp

end Label.General

end ComplexGap


end Directions.Critical
