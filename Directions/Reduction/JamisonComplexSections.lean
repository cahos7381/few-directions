module

public import Directions.Reduction.PlexCluster

/-!
# Finite complex interpolation and low-potential competitors
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Polynomial Vista Plex

variable {Q : ℝ[X][X]} {t x : ℂ}

theorem jamison_complex_sections (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (hs : 2*deficit P < P.card) (z : ℂ) :
    (fiber t Q).eval z =
      ((Vista.rays P).eval t)^2 * ∑ x ∈ P, gapsAt (P.erase x) t z / (jac P t x)^3 ∧
    (∀ x ∈ P, ‖(fiber t Q).eval (project t x)‖ * ‖jac P t x‖^2 = ‖(Vista.rays P).eval t‖^2) ∧
    (∃ x ∈ P, ‖(fiber t Q).eval z‖ * ‖jac P t x‖^3 ≤
      (P.card:ℝ)*‖(Vista.rays P).eval t‖^2 * ‖gapsAt (P.erase x) t z‖) :=
  ⟨Plex.recovery hp hq ht hs z,fun _ hx => Plex.exact_value hp hq hx ht,
    Plex.upper hp hq ht hs z⟩

theorem jamison_complex_cube (hp : Regular P) (ht : t.im ≠ 0) (H : ℂ[X])
    (hs : 2*(lines P).card+3+H.natDegree < 3*P.card) :
    ∑ x ∈ P, H.eval (project t x) / (jac P t x)^3 = 0 := by
  obtain ⟨Q,hq⟩ := Vista.table hp
  have h := Jet.count hp (by omega)
  rw [Turn.slope_count hp] at h
  exact Plex.test hp hq ht (by omega)

theorem jamison_product_rival (hp : Regular P) (ht : t.im ≠ 0)
    (hx : x ∈ P \ S) (hs : 2*(lines P).card+3+S.card < 3*P.card) :
    ∃ y ∈ (P \ S).erase x,
      ‖jac P t y‖^3 * ‖gapsAt S t (project t x)‖ ≤
       (((P \ S).erase x).card:ℝ) * ‖jac P t x‖^3 * ‖gapsAt S t (project t y)‖ := by
  obtain ⟨Q,hq⟩ := Vista.table hp
  exact rival hp hq ht hx hs

theorem jamison_product_cluster (hp : Regular P) (ht : t.im ≠ 0)
    (hx : x ∈ P) (hs : 2*(lines P).card+3+k ≤ 3*P.card)
    {B : ℝ} (hc : Plex.controls P t x B) :
    ∃ A ⊆ P.erase x, A.card = k ∧ ∀ y ∈ A, ‖jac P t y‖^3 ≤
       (P.card:ℝ) * B^(k-1) * ‖jac P t x‖^3 := by
  obtain ⟨Q,hq⟩ := Vista.table hp
  exact Plex.cluster hp hq ht hx hs hc

end Directions
