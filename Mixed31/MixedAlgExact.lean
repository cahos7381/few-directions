/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.MixedAlgUpper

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

def algebraicFrame (u : ℂ) (hi : AlgebraicIndependent K q)
    (hv : LinearIndependent (adjoin K (Set.range q)) v) (A : Finset ℂ) :
    Neigh.Frame K u q v A 1 (joint (star u q v) A).card where
  independent := hi
  vectors := hv
  step i := by rw [one_mul]; exact star_step u q v A i
  target := A ∪ outputs (star u q v) A
  includeBase := subset_union_left
  bound := target_size _ _
  offset := fun _ => 0
  into := star_into u q v A

theorem algebraic_limit (hu : u≠0) (hi : IsAlgebraic ℚ u) (hk : u∈K)
    {Q : ℕ → Fin d → ℂ} {V : ℕ → Fin r → ℂ} {W : ℕ → Finset ℂ}
    (hq : ∀ᶠ k in atTop, AlgebraicIndependent K (Q k))
    (hv : ∀ᶠ k in atTop, LinearIndependent (adjoin K (Set.range (Q k))) (V k))
    (hw : ∀ᶠ k in atTop, (W k).card≤w) :
    Tendsto (fun k => score (d+1) k (best (star u (Q k) (V k)) (W k) k))
      atTop (𝓝 (constant d r u)) := by
  apply best_limit
  · filter_upwards [hw,eventually_ge_atTop w] with k h ht using h.trans ht
  · intro x hx
    filter_upwards [lower_algebraic d r 1 hu hi hk hx,hq,hv] with k ht hj hl A hA
    exact ht hA (algebraicFrame u hj hl A)
  intro y hy
  filter_upwards [upper_algebraic d r w hi hy,hq,hw] with k ht hj hm
  exact ht _ (free_ne hj) hu hm


end Mixed

end ComplexGap

end Directions.Critical
