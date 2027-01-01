/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Dyadic.DyadicGeometry

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Transfer

namespace Dyadic

open Fibres Levels Label
open scoped Topology
variable {d n k s : ℕ} {x : Fin (d+1) → ℂ}

variable {P : Plan d n}

open IntermediateField

namespace Plan

variable (P : Plan d n)

def scale (x : Fin (d+1) → ℂ) (j : Fin n) :=
  (1-axes x P.base)*multiplier x (P.row j)

theorem scale_ne (hr : Regular x) (j : Fin n) : P.scale x j ≠ 0 := by
  have hh : (1:ℂ)≠axes x P.base := fun he =>
    (show (none : Option (Fin d))≠some P.base by simp) (hr.distinct he)
  apply mul_ne_zero (sub_ne_zero.mpr hh)
  cases P.row j with
  | none => exact one_ne_zero
  | some i => exact hr.nonzero i.succ

theorem scale_mem (x : Fin (d+1) → ℂ) (j : Fin n) : P.scale x j ∈ field (axes x) := by
  have hm (i) : axes x i ∈ field (axes x) := subset_adjoin _ _ (Set.mem_range_self i)
  apply mul_mem (sub_mem (one_mem _) (hm _))
  cases P.row j with
  | none => exact one_mem _
  | some i => exact hm i

theorem formula (hr : Regular x) (j : Fin n) :
    twist (anchor x) (P.second x) (P.site x j) = P.scale x j * (x 0)^j.val := by
  have hz := hr.ratio (some P.base)
  have hw := hr.ratio (P.row j)
  simp only [anchor,second,site,twist,bracket,chart] at hz hw ⊢
  rw [hz,hw,scale]
  simp only [multiplier]
  ring

theorem rank_eq (hi : AlgebraicIndependent ℚ x) :
    Free.rank (P.points x) (anchor x) (P.second x) (axes x)=n := by
  let v : Fin n → ℂ := fun i => (x 0)^i.val
  let K := field (axes x)
  let S := samples (P.points x) (anchor x) (P.second x)
  have hv : LinearIndependent K v := Free.Heights.powers (axis_independence hi).2 n
  have he : Submodule.span K (S:Set ℂ) = Submodule.span K (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro y hy
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      rcases P.cases hw with rfl|rfl|⟨j,rfl⟩
      · simp [twist,bracket,chart,anchor,second]
      · simp [twist,bracket]
      rw [P.formula (regular hi)]
      exact (Submodule.span K (Set.range v)).smul_mem (⟨_,P.scale_mem x j⟩ : K)
        (Submodule.subset_span (Set.mem_range_self j))
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    let a : K := ⟨_,P.scale_mem x j⟩
    have ha : a≠0 := fun he => P.scale_ne (regular hi) j (congrArg Subtype.val he)
    apply (Submodule.smul_mem_iff _ ha).mp
    change P.scale x j * (x 0)^j.val∈_
    rw [←P.formula (regular hi)]
    exact Submodule.subset_span (mem_image_of_mem _ (P.site_mem x j))
  rw [Free.rank,he,finrank_span_eq_card hv,Fintype.card_fin]

theorem limit (hi : AlgebraicIndependent ℚ x) (hn : 1≤n) :
    Free.limitAt (P.points x) d n := by
  have h : Free.limitAt (P.points x) d
      (Free.rank (P.points x) (anchor x) (P.second x) (axes x)) :=
    (P.full hi).limit (P.nonflat (regular hi) hn)
  rwa [P.rank_eq hi] at h

end Plan


end Dyadic

end Transfer

end ComplexGap

end Directions.Critical
