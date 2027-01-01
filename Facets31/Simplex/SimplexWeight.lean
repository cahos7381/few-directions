/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexInteger
public import Facets31.Simplex.SimplexLayer

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Simplex
open Real
open scoped Pointwise
variable {d k n m : ℕ} {x y z h : ℝ}

variable {c : ℝ}

private theorem tangent (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (n+1:ℝ)*u ≤ u^(n+1) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left ih hu
    have h₂ := mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) (sq_nonneg (u-1))
    rw [pow_succ _ (n+1)]
    linarith only [h₁, h₂]

/-- A linear lower support expressed in terms of the volume `k`, the
number `j` of tested points and the size `s` of the test set. -/
theorem power_support {e s j : ℕ} (hd : 0 < d) (hj : j ≤ k) (hs : j ≤ s)
    (h : 0 < k → d^d * k^(d-1) ≤ d.factorial * e^d)
    (hy : 0 < y) (hc : 0 ≤ c) (hcd : c^d * d.factorial ≤ (d:ℝ)^d) :
    y*d*(e:ℝ) ≥ c*((d+1)*(j:ℝ) - ((s:ℝ)/y^d)*k) := by
  by_cases hz : j = 0
  · rw [hz, Nat.cast_zero, mul_zero, zero_sub, mul_neg]
    exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  have hj' : 0 < j := Nat.pos_of_ne_zero hz
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hj'.trans_le hs
  have hp : (d:ℝ)^d * (k:ℝ)^(d-1) ≤ d.factorial * (e:ℝ)^d := by
    exact_mod_cast h (hj'.trans_le hj)
  have hck : c^d * (k:ℝ)^(d-1) ≤ (e:ℝ)^d := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < d.factorial by positivity)
    rw [← mul_assoc, mul_comm _ (c^d)]
    exact (mul_le_mul_of_nonneg_right hcd (by positivity)).trans hp
  have hjk : (j:ℝ) ≤ k := by exact_mod_cast hj
  have hjs : (j:ℝ) ≤ s := by exact_mod_cast hs
  let a := (s:ℝ)^((d:ℝ)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a^d = (s:ℝ) := rpow_inv_natCast_pow hs'.le hd.ne'
  have hja : c*j ≤ a*e := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd.ne').mp
    rw [mul_pow, mul_pow, ha']
    have hh : (j:ℝ)^d ≤ (k:ℝ)^(d-1)*(s:ℝ) := by
      calc
        _ = (j:ℝ)^(d-1)*j := by rw [← pow_succ, Nat.sub_add_cancel hd]
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hjk _) hjs
          (by positivity) (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
    rw [← mul_assoc, mul_comm (s:ℝ)]
    exact mul_le_mul_of_nonneg_right hck (by positivity)
  have ht : (d+1:ℝ)*a ≤ ((s:ℝ)/y^d)*a + d*y := by
    have hh := tangent d (show 0 ≤ a/y by positivity)
    rw [pow_succ, div_pow, ha'] at hh
    calc
      _ = ((d+1:ℝ)*(a/y))*y := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hh hy.le).trans
        (le_of_eq (by field_simp))
  have h₁ := mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ c*j by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hja (show 0 ≤ (d:ℝ)*y by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hjk
    (show 0 ≤ c*((s:ℝ)/y^d)*a by positivity)
  apply le_of_mul_le_mul_left _ ha
  linarith only [h₁, h₂, h₃]

variable {V : Type*} [AddCommGroup V] [DecidableEq V]
variable {v : Fin d → V} {U W S : Finset V} {f g : V → ℝ}

/-- Weighted isoperimetry for a simplex of integer-independent generators.
The ambient additive group can have torsion. -/
theorem weighted_int (hd : 0 < d) (hv : LinearIndependent ℤ v)
    (hf : ∀ x ∈ U, 0 ≤ f x) (hg : ∀ z ∈ W, 0 ≤ g z)
    (h₀ : ∀ x ∈ U, x ∈ W ∧ f x ≤ g x)
    (h₁ : ∀ x ∈ U, ∀ i, x + v i ∈ W ∧ f x ≤ g (x + v i))
    (hy : 0 < y) (hc : 0 ≤ c) (hcd : c^d * d.factorial ≤ (d:ℝ)^d) :
    y*d*((∑ z ∈ W, g z) - ∑ x ∈ U, f x) ≥
      c*((d+1)*(∑ x ∈ U∩S, f x) - ((S.card:ℝ)/y^d)*∑ x ∈ U, f x) := by
  rw [mul_sub c, ← mul_assoc c, ← mul_assoc c]
  apply layer_linear (R := fun x z => z = x ∨ ∃ i, z = x + v i) hf hg
  · intro x hx z hz
    rcases hz with rfl | ⟨i, rfl⟩
    · exact h₀ _ hx
    · exact h₁ x hx i
  · intro X _ Y _ hxy
    have hsub : X ⊆ Y := fun x hx => hxy x hx _ (Or.inl rfl)
    have hcov : Covers X (Y \ X) v := by
      intro x hx i
      exact or_iff_not_imp_left.mpr fun hh => mem_sdiff.mpr
        ⟨hxy x hx _ (Or.inr ⟨i, rfl⟩), hh⟩
    have h := power_support hd
      (card_le_card (inter_subset_left (s₁ := X) (s₂ := S)))
      (card_le_card (inter_subset_right (s₁ := X) (s₂ := S)))
      (e := (Y \ X).card) (fun hp => hcov.power_int hd hv (card_pos.mp hp)) hy hc hcd
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
      mul_sub c, ← mul_assoc c, ← mul_assoc c] at h
    exact h

theorem weighted [Module ℚ V] (hd : 0 < d) (hv : LinearIndependent ℚ v)
    (hf : ∀ x ∈ U, 0 ≤ f x) (hg : ∀ z ∈ W, 0 ≤ g z)
    (h₀ : ∀ x ∈ U, x ∈ W ∧ f x ≤ g x)
    (h₁ : ∀ x ∈ U, ∀ i, x + v i ∈ W ∧ f x ≤ g (x + v i))
    (hy : 0 < y) (hc : 0 ≤ c) (hcd : c^d * d.factorial ≤ (d:ℝ)^d) :
    y*d*((∑ z ∈ W, g z) - ∑ x ∈ U, f x) ≥
      c*((d+1)*(∑ x ∈ U∩S, f x) - ((S.card:ℝ)/y^d)*∑ x ∈ U, f x) :=
  weighted_int hd (hv.restrict_scalars' ℤ) hf hg h₀ h₁ hy hc hcd

end Simplex

end ComplexGap


end Directions.Critical
