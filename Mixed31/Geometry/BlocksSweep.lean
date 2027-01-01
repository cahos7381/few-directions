/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.BlocksData

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

namespace Blocks

open Fibres Real Label.General
open scoped Pointwise Topology
variable {d k e m M H N J : ℕ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X C Y Z : ℝ}

variable (h : Certificate B A e m C ρ)
variable {level : ℝ}

theorem Certificate.cross_cost (U : Finset (Grid d)) (M : ℕ) :
    (∑ w∈checks B U A M, (h.high w - h.low w)) ≤
      U.card*(B.card:ℝ)*M^d*(C*e) := by
  rw [checks,sum_product_right]
  refine le_trans (b:=∑ _p∈(univ (α:=B) ×ˢ box d M),
    ∑ _n∈U, C*e) ?_ ?_
  · apply sum_le_sum
    intro p _
    rw [sum_product]
    refine sum_le_sum fun n _ => ?_
    refine (le_of_eq ?_).trans (h.change p.1 (n-outer m p.2))
    refine sum_congr rfl fun x _ => ?_
    simp only [high,low,show n+p.1.val-outer m p.2=n-outer m p.2+p.1.val by abel]
    rcases le_total (h.input (n-outer m p.2) x)
      (h.output (n-outer m p.2+p.1.val) (h.move p.1 x)) with he|he
    · rw [max_eq_right he,min_eq_left he,abs_of_nonneg (sub_nonneg.mpr he)]
    rw [max_eq_left he,min_eq_right he,abs_of_nonpos (sub_nonpos.mpr he)]
    ring
  simp only [sum_const,nsmul_eq_mul,card_product,card_univ,Fintype.card_coe,
    box_card,Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by ring)

theorem Certificate.bad (hm : 0<m) (M : ℕ) (level : ℝ) :
    let U := box d (m*M)
    U.card*(A.card:ℝ) - ∑ n∈U, ((h.inputs U level n).card:ℝ) ≤
      ((crosses (checks B U A M) h.low h.high level).card:ℝ) := by
  intro U
  unfold inputs
  rw [←bad_count]
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn Prod.fst
  rintro ⟨n,x⟩ hp
  obtain ⟨hnx,hb⟩ := mem_filter.mp hp
  obtain ⟨hn,_⟩ := mem_product.mp hnx
  by_contra hh
  apply hb
  intro i
  ext z
  rw [tagOf,tagOf,mem_filter,mem_filter]
  apply and_congr_right
  intro hz
  have hw : ((n,x),i,part m z) ∈ checks B U A M :=
    mem_product.mpr ⟨hnx,mem_product.mpr ⟨mem_univ _,part_mem hm hz⟩⟩
  constructor
  · intro hl
    by_contra! hg
    exact hh ⟨_,mem_filter.mpr ⟨hw,lt_of_le_of_lt (min_le_right _ _) hg,
      hl.trans (le_max_left _ _)⟩,rfl⟩
  intro hl
  by_contra! hg
  exact hh ⟨_,mem_filter.mpr ⟨hw,lt_of_le_of_lt (min_le_left _ _) hg,
    hl.trans (le_max_right _ _)⟩,rfl⟩


end Blocks

end Label

end ComplexGap

end Directions.Critical
