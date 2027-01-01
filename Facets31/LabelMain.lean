/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelEstimate
public import Facets31.Labels.LabelSharp

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {C M k : ℕ}

/-- The sharp lower bound is uniform over all specializations satisfying
independence. Only the two dimensions and the translation cost enter. -/
theorem lower (hd : 0<d) (hr : 0<r) (C : ℕ)
    {a : ℝ} (ha : a < (r:ℝ)*d^(d-1)/d.factorial) :
    ∀ᶠ k : ℕ in atTop, ∀ {q : Fin d → ℂ} {v : Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
      A.card=k → Frame q v A C e →
        a < ((e:ℝ)/k)^d*log k/log (log k) := by
  filter_upwards [sharp (C:=C) hd hr ha] with k hk q v A e hA h
  exact hk _ (hA ▸ h.estimate hd hr)


end Label

end ComplexGap

end Directions.Critical
