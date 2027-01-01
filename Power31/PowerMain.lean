/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.PowerAngular
public import Power31.Injective.WildInjective
public import Power31.RealPrincipal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Power

open Literal LinearBound Rank.Wild.Drawing

/-- The last of the three mutually exclusive configurations. -/
theorem injective_excluded (D : ℕ) : Excluded D SimpleBreak :=
  fun e h _ => e.no_injective_multiple h

/-- Unconditional polynomial alternative, with the original direction convention. -/
theorem power_chief {D : ℕ} (hd : 2 ≤ D) : PowerChief D :=
  simple_reduction hd (injective_excluded D)

theorem root_card {n b k : ℕ} (hk : 0 < k) (h : n ≤ b^k) :
    (n:ℝ) ^ ((k:ℝ)⁻¹) ≤ (b:ℝ) := by
  have h' : (n:ℝ) ≤ (b:ℝ)^k := by exact_mod_cast h
  exact (Real.rpow_le_rpow (by positivity) h' (by positivity : (0:ℝ) ≤ (k:ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (by positivity) hk.ne')

/-- An unrestricted power bound. The witness may be collinear, in which case
the quadratic can be taken to be a product of two distinct parallel lines. -/
theorem elekes_power {C : ℝ} (hc : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      ((slopes P).card : ℝ) ≤ C*P.card →
      ∃ X ⊆ P, (P.card:ℝ)^δ ≤ X.card ∧
        (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
          ∀ z ∈ X, a*z.re^2+b*z.re*z.im+c*z.im^2+d*z.re+e*z.im+f = 0) ∧
        (NoThreeCollinear X ∨ Collinear ℝ (X : Set ℂ)) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (C+2)
  have hd : 2 ≤ D := by exact_mod_cast (show (2:ℝ) ≤ D by linarith)
  obtain ⟨k,N,hk,hN⟩ := (power_chief hd).elekes
  refine ⟨(k:ℝ)⁻¹,by positivity,N,?_⟩
  intro P hn hm
  have hm' : (slopes P).card ≤ D*P.card := by
    exact_mod_cast hm.trans (mul_le_mul_of_nonneg_right (show C ≤ D by linarith)
      (Nat.cast_nonneg P.card))
  obtain ⟨X,hX,hx,he,h⟩ := hN P hn hm'
  exact ⟨X,hX,root_card hk hx,he,h⟩

/-- For every fixed integer D ≥ 1, the exponent works simultaneously for
every real ratio C below D+1. The starting size may depend on C. -/
theorem line_or_principal {D : ℕ} (hd : 1 ≤ D) :
    ∃ k : ℕ, 0 < k ∧ ∀ C : ℝ, C < D+1 →
      ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
        ((slopes P).card : ℝ) ≤ C*P.card →
        ((∃ X, Trace P X D) ∧ ¬LongLine P k) ∨ (LongLine P k ∧ ¬LineBound P (2*D+1)) :=
  strip (power_chief (D:=D+1) (by omega)) hd

end Directions.BandGap.Lift.Power
