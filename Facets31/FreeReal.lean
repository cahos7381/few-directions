/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.FreeMoving

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace RealModel

namespace Cartesian

/-! Sharp constant for three moving real points off a line. -/

open Levels.Free Real

def pair (p z w : ℝ × ℝ) : Fin 2 → ℝ := ![p.2/z.2,p.2/w.2]

theorem lift_pair (p z w : ℝ × ℝ) (h : AlgebraicIndependent ℚ (pair p z w)) :
    AlgebraicIndependent ℚ (Levels.Free.ratios (liftPoint p) (liftPoint z) (liftPoint w)) := by
  let f := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hf : Function.Injective f := Complex.ofReal_injective
  have he : Levels.Free.ratios (liftPoint p) (liftPoint z) (liftPoint w) = f ∘ pair p z w := by
    funext i
    revert i
    rw [Fin.forall_fin_two]
    simp [Levels.Free.ratios,pair,liftPoint,f]
  rw [he]
  exact h.map' hf

theorem independent_triangle {p z w : ℕ → ℝ × ℝ}
    (h : ∀ᶠ k in atTop, (p k).2≠0 ∧ (z k).2≠0 ∧ (w k).2≠0 ∧
      ((z k).1-(p k).1)*((w k).2-(p k).2) ≠ ((z k).2-(p k).2)*((w k).1-(p k).1) ∧
      AlgebraicIndependent ℚ (pair (p k) (z k) (w k)))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => ((leastExcess {p k,z k,w k} k (mark k):ℝ)/k)^2*
      log k/log (log k)) atTop (nhds 1) := by
  simp_rw [least_eq,liftTemplate,image_insert,image_singleton]
  apply moving_triangle (p:=liftPoint ∘ p) (z:=liftPoint ∘ z) (w:=liftPoint ∘ w)
  filter_upwards [h] with k hk
  obtain ⟨hp,hz,hw,ht,hi⟩ := hk
  refine ⟨Complex.ofReal_ne_zero.mpr hp,Complex.ofReal_ne_zero.mpr hz,
    Complex.ofReal_ne_zero.mpr hw,?_,lift_pair _ _ _ hi⟩
  unfold determinant
  dsimp only [Function.comp_apply,liftPoint]
  exact sub_ne_zero.mpr (by exact_mod_cast ht)


end Cartesian

end RealModel

end ComplexGap

end Directions.Critical
