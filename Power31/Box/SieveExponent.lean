/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Box.SieveThreshold
public import Power31.Box.BoxConics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

/-! The endpoint obstruction to an exponent above the reciprocal dimension. -/

open Literal
variable {d : ℕ} {C δ K : ℝ}

/-- The slope inequality is strict at the zeta threshold itself. -/
theorem projected_box_zeta (hd : 2 ≤ d) (M : ℕ) :
    ∃ q : ℕ, M ≤ q ∧ ∃ P : Finset ℂ, P.card = q^d ∧
      ((slopes P).card:ℝ) < (2:ℝ)^(d-1)/boxZeta d * P.card ∧
      LineBound P q ∧ ∀ X ⊆ P, OnConic X → X.card ≤ 2*q := by
  obtain ⟨m,hm,hh⟩ := small_directions hd (M+5)
  obtain ⟨u,g⟩ := exists_generic d (m+1)
  let S : Finset (Point d (m+1)) := univ
  have hP : (S.image (project u)).card = (m+1)^d := by
    rw [card_image_of_injective _ g.inj]
    simp [S,Point]
  refine ⟨m+1,by omega,_,hP,?_,g.lines (by omega) S,g.all_conics (by omega) S⟩
  rw [hP,Nat.cast_pow,Nat.cast_succ]
  exact hh u S

theorem beyond_threshold (hd : 2 ≤ d) (hδ : 1/(d:ℝ) < δ) (hK : 0 < K)
    {x : ℝ} (hx : (2/K)^((d:ℝ)*δ-1)⁻¹ < x) :
    2*x < K*(x^d)^δ := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hp : 0 < (d:ℝ)*δ-1 := by
    rw [div_lt_iff₀ hd'] at hδ
    linarith
  have hx' : 0 < x := lt_trans (by positivity) hx
  have hh := Real.rpow_lt_rpow (by positivity) hx hp
  rw [Real.rpow_inv_rpow (by positivity) hp.ne',Real.rpow_sub hx',
    Real.rpow_natCast_mul hx'.le,Real.rpow_one,div_lt_div_iff₀ hK hx'] at hh
  exact hh.trans_eq (mul_comm ..)

/-- No uniform quadratic-trace conclusion above exponent 1/d is possible when
the linear coefficient is at least 2^(d-1)/ζ(d), including equality and d=2. -/
theorem exponent_obstruction_zeta (hd : 2 ≤ d) (hc : (2:ℝ)^(d-1)/boxZeta d ≤ C)
    (hδ : 1/(d:ℝ) < δ) {K : ℝ} (hK : 0 < K) (N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧ ((slopes P).card:ℝ) < C*P.card ∧
      ∀ X ⊆ P, OnConic X → (X.card:ℝ) < K*(P.card:ℝ)^δ := by
  obtain ⟨a,ha⟩ := exists_nat_gt ((2/K)^((d:ℝ)*δ-1)⁻¹)
  obtain ⟨q,hq,P,hP,hs,_,hx⟩ := projected_box_zeta hd (a+N)
  have hn : N ≤ q^d := (show N ≤ q by omega).trans (Nat.le_self_pow (by omega) _)
  have hh := beyond_threshold hd hδ hK
    (ha.trans_le (show (a:ℝ) ≤ q by exact_mod_cast (show a ≤ q by omega)))
  refine ⟨P,by rwa [hP],hs.trans_le (mul_le_mul_of_nonneg_right hc (by positivity)),?_⟩
  intro X hX hg
  rw [hP,Nat.cast_pow]
  exact lt_of_le_of_lt (by exact_mod_cast hx X hX hg) hh

end Directions.BandGap.Lift.Box
