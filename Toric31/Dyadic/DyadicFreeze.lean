/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Dyadic.DyadicRank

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

abbrev Index (n : ℕ) := Option (Option (Fin n))
abbrev Ring (d : ℕ) := MvPolynomial (Fin (d+1)) ℚ

def horizontal (d : ℕ) : Index n → Ring d
  | none => 0
  | some none => 0
  | some (some j) => MvPolynomial.X 0 ^ j.val

namespace Plan

variable (P : Plan d n)

def level : Index n → Option (Fin d)
  | none => none
  | some none => some P.base
  | some (some j) => P.row j

def vertical (j : Index n) : Ring d :=
  ∏ i∈keep (P.level j), MvPolynomial.X i.succ

theorem eval_vertical (x : Fin (d+1) → ℂ) (j : Index n) :
    specialization x (P.vertical j) = ordinate x (P.level j) := by
  rw [vertical,map_prod]
  exact prod_congr rfl fun _ _ => MvPolynomial.aeval_X _ _

theorem eval_points (x : Fin (d+1) → ℂ) :
    template (specialization x) (horizontal d) P.vertical = P.points x := by
  let f := fun j : Index n => (specialization x (horizontal d j),specialization x (P.vertical j))
  have h₀ : f none = anchor x := by simp [f,P.eval_vertical,level,horizontal,anchor]
  have h₁ : f (some none) = P.second x := by simp [f,P.eval_vertical,level,horizontal,second]
  have hs (j : Fin n) : f (some (some j)) = P.site x j := by
    dsimp only [f,horizontal]
    rw [P.eval_vertical,map_pow,show specialization x (MvPolynomial.X 0)=x 0
      from MvPolynomial.aeval_X _ _]
    rfl
  ext w
  change w∈univ.image f ↔ _
  constructor
  · intro hw
    obtain ⟨(_|(_|j)),_,rfl⟩ := mem_image.mp hw
    · rw [h₀];exact P.first_mem x
    · rw [h₁];exact P.second_mem x
    rw [hs];exact P.site_mem x j
  intro hw
  rcases P.cases hw with rfl|rfl|⟨j,rfl⟩
  · exact mem_image.mpr ⟨_,mem_univ _,h₀⟩
  · exact mem_image.mpr ⟨_,mem_univ _,h₁⟩
  exact mem_image.mpr ⟨_,mem_univ _,hs j⟩

theorem frozen (hi : AlgebraicIndependent ℚ x) (K : ℕ) :
    ∀ᶠ m in atTop, ∀ k ≤ K, ∀ mark : Bool,
      attainable (P.points (power_point m)) k mark = attainable (P.points x) k mark := by
  refine (Filter.eventually_all_finite (Set.finite_Iic K)).mpr fun k _ => ?_
  filter_upwards [equal_spectra (specialization x) (power_map (d+1)) (power hi)
    (horizontal d) P.vertical k] with m hm mark
  simpa only [power_map,P.eval_points] using hm mark

end Plan


end Dyadic

end Transfer

end ComplexGap

end Directions.Critical
