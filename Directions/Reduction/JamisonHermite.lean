module

public import Directions.Reduction.HermiteWitness

/-!
# Exact Hermite data and nonzero simultaneous balances
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Polynomial Vista Hermite

variable {Q : ℝ[X][X]} {x y : ℂ} {t : ℝ}

theorem jamison_hermite_node (hp : Regular P) (hq : Table P Q)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (ht : slope x y = t) :
    0 < (atTime t Q).eval (Hermite.level t x) ∧
    (derivative (atTime t Q)).eval (Hermite.level t x) / (atTime t Q).eval (Hermite.level t x) =
      -2 * force P t x y := by
  refine ⟨hit hp hq hx hy hne ht,?_⟩
  rw [← prime_value,table_value hq hx]
  exact log_derivative hp hq hx hy hne ht

/-- Rows are vertices and columns are slopes. The same nonzero matrix balances both.
The three column sums encode all affine tests. -/
theorem jamison_double_balance (hp : Regular P) (hn : 3 ≤ P.card)
    (hs : 2*(lines P).card+3 < 3*P.card) :
    ∃ c : ℝ → ℂ → ℝ, (∃ t ∈ slopeSet P, ∃ x ∈ P, c t x ≠ 0) ∧
      (∀ x ∈ P, ∑ t ∈ slopeSet P, c t x = 0) ∧
      (∀ t ∈ slopeSet P, ∑ x ∈ P, c t x = 0 ∧
         ∑ x ∈ P, x.re * c t x = 0 ∧ ∑ x ∈ P, x.im * c t x = 0) ∧
      (∀ t, ∀ x ∈ vacancy P t, c t x = 0) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → c (slope x y) x = -c (slope x y) y ∧
         (c (slope x y) x ≠ 0 ↔ force P (slope x y) x y ≠ 0)) := by
  obtain ⟨Q,hq⟩ := Vista.table hp
  refine ⟨flux P Q,witness hp hq hn,fun _ hx => balances hp hq hn hs hx,
    fun _ ht => flux_column hp hq hs ht,fun _ _ hx => flux_vacant hp hx Q,?_⟩
  intro x hx y hy hne
  refine ⟨?_,flow_ne hp hq hx hy hne rfl⟩
  rw [flux_eq hp hx hy hne rfl,flux_eq hp hy hx hne.symm (slope_symm y x)]
  exact Hermite.skew hp hx hy hne Q

theorem jamison_flux_moments (hp : Regular P) (hq : Table P Q)
    (hx : x ∈ P) (hn : 3 ≤ P.card) (hs : 2*(lines P).card+3+k < 3*P.card) :
    ∑ y ∈ P.erase x, slope x y ^ k * flow P Q x y = 0 := by
  have hh := Jet.count hp (by omega)
  rw [Turn.slope_count hp] at hh
  exact vanish hp hq hx hn (by omega)

theorem jamison_support_companion (hp : Regular P) (hn : 3 ≤ P.card)
    (hs : 2*(lines P).card+3 < 3*P.card)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (ht : slope x y = t)
    (hh : (∀ z ∈ (P.erase x).erase y, Hermite.level t z < Hermite.level t x) ∨
      (∀ z ∈ (P.erase x).erase y, Hermite.level t x < Hermite.level t z)) :
    ∃ z ∈ (P.erase x).erase y, ∃ a ∈ (P.erase x).erase y, z ≠ a ∧ slope z a = t :=
  companion hp hs hx hy hne ht (one_side hn hh)

end Directions
