/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.SixOrder

/-!
# Archimedean bounds for products of cyclotomic integers
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Fourteen
namespace Six
open _root_.Fourteen.Torsion IntermediateField
open scoped ComplexConjugate
theorem disk {a : ℂ} (ha : IsIntegral ℤ a) (hn : a≠0)
    (he : ∀ σ : ℂ ≃+* ℂ, ‖σ a‖≤1) : ‖a‖=1 := by
  obtain ⟨n,hp,hq⟩ := integer_torsion ha hn he
  exact root_unit hp hq

theorem large {a : ℂ} (ha : IsIntegral ℤ a) (hn : a≠0) :
    ∃ σ : ℂ ≃+* ℂ, 1≤‖σ a‖ := by
  by_contra! he
  exact (he (RingEquiv.refl ℂ)).ne (disk ha hn (fun σ => (he σ).le))

end Six
end Fourteen
