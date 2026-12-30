module

public import Lift30.Background.Results.JamisonFour

/-!
# Continuum many points of infinite order on the circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Moduli

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Cardinal
variable {P Q S V R A B : Finset ℂ} {F L : PlaneMap}
  {x y z p q g α β : ℂ} {i j k l h n m N r : ℕ}

def Free (g : ℂ) := ‖g‖=1 ∧ ∀ j : ℕ, 0<j → g^j≠1

theorem Free.sep (f : Free g) (hh : 0<h) (l : ℕ) : Distinct (g^h) l := by
  intro i hi _ he
  exact f.2 (h*i) (Nat.mul_pos hh hi) (by rw [pow_mul,he])

theorem Free.plain (f : Free g) (l : ℕ) : Distinct g l := fun i hi _ => f.2 i hi

theorem circle_lower : 𝔠 ≤ Cardinal.mk {g : ℂ | ‖g‖=1} := by
  let I := Set.Ioo (0:ℝ) 1
  let f : I → {g : ℂ | ‖g‖=1} :=
    fun t => ⟨Approximation.turn t,by simp [Approximation.turn,norm_exp]⟩
  rw [←mk_Ioo_real (show (0:ℝ)<1 by norm_num)]
  refine mk_le_of_injective (f:=f) ?_
  intro x y he
  obtain ⟨k,hk⟩ := Approximation.turn_eq.mp (congrArg Subtype.val he)
  have hx : 0<x.val ∧ x.val<1 := x.property
  have hy : 0<y.val ∧ y.val<1 := y.property
  have hl : (-1:ℝ)<k := by linarith
  have hr : (k:ℝ)<1 := by linarith
  norm_cast at hl hr
  rw [show k=0 by omega,Int.cast_zero,add_zero] at hk
  exact Subtype.ext hk

theorem free_size (B : Finset ℂ) :
    Cardinal.mk {g : ℂ | Free g ∧ g∉B}=𝔠 := by
  let Z := (⋃ j : ℕ, (↑(roots j) : Set ℂ)) ∪ ↑B
  have hz : Z.Countable :=
    (Set.countable_iUnion (fun j => (finite_toSet (roots j)).countable)).union
      (finite_toSet B).countable
  have hh : Cardinal.mk Z≤ℵ₀ := mk_le_aleph0_iff.mpr hz
  have hs : {g : ℂ | ‖g‖=1} ⊆ {g : ℂ | Free g ∧ g∉B} ∪ Z := by
    intro g hg
    refine or_iff_not_imp_right.mpr fun h => ⟨⟨hg,fun j hj he => ?_⟩,fun ht => h (.inr ht)⟩
    exact h (.inl (Set.mem_iUnion.mpr ⟨j,(mem_roots hj).mpr he⟩))
  refine le_antisymm ((mk_set_le _).trans mk_complex.le) ?_
  by_contra! he
  exact (add_lt_of_lt aleph0_lt_continuum.le he (hh.trans_lt aleph0_lt_continuum)).not_ge
    (circle_lower.trans ((mk_le_mk_of_subset hs).trans (mk_union_le ..)))

end Turn.Moduli

end Directions
