/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.MixedAlgLower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Real Label
open scoped Pointwise Topology
variable {d r b k e C L : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ} {a κ ρ : ℝ}

open Two
variable {u x : ℂ} {S : Finset Chart} {W : Finset ℂ} {w : ℕ}

open Fibres Levels IntermediateField
variable {T : Finset Point} {p z : Point}

variable {K : IntermediateField ℚ ℂ}

theorem constant_eq (d r : ℕ) (u : ℂ) :
    constant d r u = MixedMahler.rate d r (primitivePoly u) := by
  rw [constant,weight,←LocalSize.measure_identity]
  rfl

theorem upper_algebraic (d r w : ℕ) (hi : IsAlgebraic ℚ u)
    (ha : constant d r u < a) :
    ∀ᶠ k : ℕ in atTop, ∀ {q : Fin d → ℂ} (v : Fin r → ℂ) {W : Finset ℂ},
      (∀ i,q i ≠ 0) → u ≠ 0 → W.card≤w → ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
        score (d+1) k (joint (star u q v) A).card < a := by
  rw [constant_eq] at ha
  filter_upwards [MixedMahler.uniform d r 1 0 (r+(d+1)) w
      (Height.primitive_nonzero _) le_rfl ha] with k hk q v W hq hu hw
  obtain ⟨D,hc,hm⟩ := MixedSharp.translated v (units hu hq) _ (offsets u q v)
  exact hk _ (by rw [units_zero];exact Height.primitive_root hi)
    _ (star_card u q v) (allowed hu hq v) D hc hm W hw

theorem free_ne (hi : AlgebraicIndependent K q) (i : Fin d) : q i ≠ 0 := by
  exact fun he => hi.transcendental i (he ▸ isAlgebraic_zero)


end Mixed

end ComplexGap

end Directions.Critical
