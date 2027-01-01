/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Box.BoxDirections
public import Power31.Box.BoxConics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

open Matrix MvPolynomial

/-! The exponent must depend on the direction ratio. -/

open Literal
variable {d k : ℕ} {C δ : ℝ}

/-- A projected integer box with few directions and no large quadratic trace.
The direction count is unoriented. All nonzero polynomials of degree at most two
are covered, including products of two linear factors. -/
theorem projected_box (hd : 1 ≤ d) (hk : 2 ≤ k) :
    ∃ P : Finset ℂ, P.card = (2*k+1)^d ∧ 2*(slopes P).card < (2^d-1)*P.card ∧
      LineBound P (2*k+1) ∧ ∀ X ⊆ P, OnConic X → X.card ≤ 2*(2*k+1) := by
  obtain ⟨u,g⟩ := exists_generic d (2*k+1)
  let S : Finset (Point d (2*k+1)) := univ
  have hP : (S.image (project u)).card = (2*k+1)^d := by
    rw [card_image_of_injective _ g.inj]
    simp [S,Point]
  exact ⟨_,hP,by rw [hP];exact direction_ratio hd u k S,
    g.lines (by omega) S,g.all_conics (by omega) S⟩

theorem beyond (hd : 1 ≤ d) (hδ : 1/(d:ℝ) < δ) {K : ℝ} (hK : 0 < K) (N : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ N ≤ (2*k+1)^d ∧
      (2:ℝ)*(2*k+1) < K*((2*(k:ℝ)+1)^d)^δ := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)*δ-1 := by
    rw [div_lt_iff₀ hd'] at hδ
    linarith
  obtain ⟨m,hm⟩ := exists_nat_gt ((2/K)^((d:ℝ)*δ-1)⁻¹)
  let k := m+N+2
  have ht : m ≤ 2*k+1 := by unfold k; omega
  have hu : (2/K)^((d:ℝ)*δ-1)⁻¹ < (2*(k:ℝ)+1) :=
    hm.trans_le (by exact_mod_cast ht)
  have hh := Real.rpow_lt_rpow (by positivity) hu hp
  have hk : 0 < 2*(k:ℝ)+1 := by positivity
  rw [Real.rpow_inv_rpow (by positivity) hp.ne', Real.rpow_sub hk,
    Real.rpow_natCast_mul hk.le,Real.rpow_one] at hh
  refine ⟨k,by unfold k;omega,le_trans (by unfold k;omega : N ≤ 2*k+1)
    (Nat.le_self_pow (by omega) _),?_⟩
  rw [div_lt_div_iff₀ hK hk] at hh
  exact hh.trans_eq (mul_comm ..)

theorem exponent_obstruction (hd : 1 ≤ d) (hc : (2:ℝ)^d-1 ≤ 2*C)
    (hδ : 1/(d:ℝ) < δ) {K : ℝ} (hK : 0 < K) (N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧ ((slopes P).card:ℝ) < C*P.card ∧
      ∀ X ⊆ P, OnConic X → (X.card:ℝ) < K*(P.card:ℝ)^δ := by
  obtain ⟨k,hk,hn,he⟩ := beyond hd hδ hK N
  obtain ⟨P,hP,hm,_,hX⟩ := projected_box hd hk
  have hh : (2:ℝ)*(slopes P).card < (2^d-1)*(P.card:ℝ) := by
    have h : (1:ℕ) ≤ 2^d := Nat.one_le_pow d 2 (by decide)
    exact_mod_cast hm
  refine ⟨P,by rwa [hP],?_,?_⟩
  · linarith only [hh,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg P.card)]
  intro X hx hg
  rw [hP,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact lt_of_le_of_lt (by exact_mod_cast hX X hx hg) he

/-- No one positive exponent works across all fixed linear budgets,
even if the prefactor and threshold can depend on the budget. -/
theorem no_uniform_exponent (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 < K → ∀ N : ℕ,
      ∃ P : Finset ℂ, N ≤ P.card ∧ ((slopes P).card:ℝ) < C*P.card ∧
        ∀ X ⊆ P, OnConic X → (X.card:ℝ) < K*(P.card:ℝ)^δ := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/δ)
  have hh : (0:ℝ) < d := lt_trans (by positivity) hd
  have ht : 1/(d:ℝ) < δ := by
    rw [div_lt_iff₀ hh]
    rw [div_lt_iff₀ hδ] at hd
    rwa [mul_comm]
  refine ⟨(2:ℝ)^d,by positivity,?_⟩
  intro K hK N
  exact exponent_obstruction (Nat.cast_pos.mp hh) (by linarith [show (0:ℝ) < 2^d by positivity]) ht hK N

end Directions.BandGap.Lift.Box
