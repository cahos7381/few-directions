module

public import Addenda.Limits.BandGapPolygonFinite

/-!
# Unique affine regular completions and the exact number of possible added vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open Turn Turn.Span Phase

variable {P A B S T U : Finset ℂ} {m n h k l d N : ℕ} {x y z : ℂ} {F G : PlaneMap}

theorem jamison_band_polygon_intersection (ha : WholePolygon A m) (hb : WholePolygon B n)
    (hp : 5 ≤ (A ∩ B).card) : WholePolygon (A ∩ B) (m.gcd n) :=
  whole_meet ha hb hp

theorem jamison_band_polygon_join (ha : WholePolygon A m) (hb : WholePolygon B n)
    (hp : 5 ≤ (A ∩ B).card) :
    ∃! U : Finset ℂ, WholePolygon U (m.lcm n) ∧ A ∪ B ⊆ U ∧
      ∀ S k, WholePolygon S k → A ∪ B ⊆ S → U ⊆ S :=
  whole_join ha hb hp

theorem jamison_band_polygon_directions (hp : 5 ≤ P.card) (hf : Jet.fits P) :
    ExactOrder P (lines P).card :=
  polygon_exact hp hf

theorem jamison_band_polygon_frame (hp : 5 ≤ P.card) (ho : ExactOrder P h) :
    ∃ F : PlaneMap, ∀ k : ℕ, 0 < k → ∀ A : Finset ℂ,
      (WholePolygon A k ∧ P ⊆ A) ↔ h ∣ k ∧ A.image F = roots k :=
  polygon_coherent hp ho

theorem jamison_band_polygon_unique (hp : 5 ≤ P.card) (ho : ExactOrder P h) (hk : 0 < k) :
    (∃! A : Finset ℂ, WholePolygon A k ∧ P ⊆ A) ↔ h ∣ k :=
  polygon_order_unique hp ho hk

theorem jamison_band_polygon_enlargements (hp : 5 ≤ P.card) (ho : ExactOrder P h) :
    ∃ F : PlaneMap, ∀ k : ℕ, 0 < k → ∀ B : Finset ℂ,
      FitsOrder (P ∪ B) k ↔ h ∣ k ∧ ∀ x ∈ B, (F x)^k = 1 :=
  polygon_enlargements hp ho

theorem jamison_band_polygon_new_points (hp : 5 ≤ P.card) (ho : ExactOrder P h) (hk : 0 < k) :
    (pointOrderSet P (h*k) \ (P : Set ℂ)).ncard =
      h * k.totient - (if k = 1 then P.card else 0) :=
  polygon_new_count hp ho hk

theorem jamison_band_polygon_finite (hp : 5 ≤ P.card) (r n : ℕ) :
    (addedOrderSet P r n).Finite :=
  polygon_choices_finite hp r n

theorem jamison_band_polygon_choices (hp : 5 ≤ P.card) (ho : ExactOrder P h) (hk : 0 < k)
    (r : ℕ) :
    ((addedOrderSet P r (h*k)).ncard : ℤ) =
    ∑ a ∈ k.divisorsAntidiagonal, ArithmeticFunction.moebius a.1 *
      (((h*a.2-P.card).choose r : ℕ) : ℤ) :=
  polygon_choices_count hp ho hk r

end Directions
