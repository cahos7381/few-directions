/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Specialization.TransferAttainable

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer

/-! Finite specialization of the direction problem. No positivity,
general position, height or admissibility hypotheses are required. -/

variable {R J : Type*} [CommRing R] [Fintype J]

theorem equal_spectra (φ : R →+* ℂ) {α : Type*} {l : Filter α} (ψ : α → R →+* ℂ)
    (h : ∀ x, ∀ᶠ n in l, ψ n x=0 ↔ φ x=0) (X Y : J → R) (k : ℕ) :
    ∀ᶠ n in l, ∀ mark : Bool,
      attainable (template (ψ n) X Y) k mark=attainable (template φ X Y) k mark := by
  filter_upwards [compatible_along (board (Fin k) X Y) φ ψ h] with n hn mark
  exact hn.symm.attainable_eq mark

theorem equal_prices (φ : R →+* ℂ) (ψ : ℕ → R →+* ℂ)
    (h : ∀ x, ∀ᶠ n in atTop, ψ n x=0 ↔ φ x=0)
    (X Y : J → R) (k : ℕ) (mark : Bool) :
    ∀ᶠ n in atTop,
      Fibres.leastExcess (univ.image fun j => (ψ n (X j),ψ n (Y j))) k mark =
      Fibres.leastExcess (univ.image fun j => (φ (X j),φ (Y j))) k mark := by
  filter_upwards [equal_spectra φ ψ h X Y k] with n hn
  exact congrArg sInf (hn mark)

theorem equal_prices_through (φ : R →+* ℂ) {α : Type*} {l : Filter α} (ψ : α → R →+* ℂ)
    (h : ∀ x, ∀ᶠ n in l, ψ n x=0 ↔ φ x=0) (X Y : J → R) (K : ℕ) :
    ∀ᶠ n in l, ∀ k ≤ K, ∀ mark : Bool,
      Fibres.leastExcess (template (ψ n) X Y) k mark =
      Fibres.leastExcess (template φ X Y) k mark := by
  refine (Filter.eventually_all_finite (Set.finite_Iic K)).mpr fun k _ => ?_
  filter_upwards [equal_spectra φ ψ h X Y k] with n hn mark
  exact congrArg sInf (hn mark)

theorem prices_of_kernel (φ ψ : R →+* ℂ) (h : ∀ x, ψ x=0 ↔ φ x=0)
    (X Y : J → R) (k : ℕ) (mark : Bool) :
    Fibres.leastExcess (template ψ X Y) k mark=Fibres.leastExcess (template φ X Y) k mark :=
  (compatible_kernel (board (Fin k) X Y) φ ψ h).symm.price_eq mark

end Directions.Critical.ComplexGap.Transfer
