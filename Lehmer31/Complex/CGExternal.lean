/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGBase
public import Mathlib.NumberTheory.MahlerMeasure

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The polynomial, expanding algebraic integer and non-torsion formulations of Lehmer's problem. -/

namespace ComplexGap

open Polynomial

/-- The usual exponential Mahler measure after extending coefficients to the complex numbers. -/
def polyMeasure (p : ℤ[X]) := (p.map (algebraMap ℤ ℂ)).mahlerMeasure

def PolynomialBound (b : ℝ) : Prop :=
  ∀ p : ℤ[X], p ≠ 0 → 1 < polyMeasure p → b ≤ polyMeasure p

def MonicBound (b : ℝ) : Prop :=
  ∀ p : ℤ[X], p.Monic → 1 < polyMeasure p → b ≤ polyMeasure p

def ExpandingBound (b : ℝ) : Prop :=
  ∀ q : ℂ, 1 < ‖q‖ → IsIntegral ℤ q → b ≤ mass q

def NontorsionBound (b : ℝ) : Prop :=
  ∀ q : ℂ, q ≠ 0 → (∀ n : ℕ, 0 < n → q^n ≠ 1) → IsIntegral ℤ q → b ≤ mass q

def PolynomialLehmer : Prop := ∃ b : ℝ, 1 < b ∧ PolynomialBound b

variable {q : ℂ} {p : ℤ[X]} {b : ℝ}

theorem polyMeasure_product (p : ℤ[X]) :
    polyMeasure p = |(p.leadingCoeff : ℝ)| *
      ((p.aroots ℂ).map (fun z => max (1:ℝ) ‖z‖)).prod := by
  rw [polyMeasure,mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    leadingCoeff_map_of_injective (algebraMap ℤ ℂ).injective_int]
  change ‖(p.leadingCoeff : ℂ)‖ * _ = _
  rw [Complex.norm_intCast]

theorem monic_product (hp : p.Monic) :
    polyMeasure p = ((p.aroots ℂ).map (fun z => max (1:ℝ) ‖z‖)).prod := by
  simp [polyMeasure_product,hp.leadingCoeff]

theorem polyMeasure_minpoly (hi : IsIntegral ℤ q) :
    polyMeasure (minpoly ℤ q) = mass q := monic_product (minpoly.monic hi)

theorem outside_minpoly (hi : IsIntegral ℤ q) (hq : 1 < ‖q‖) : 1 < mass q := by
  have hm : q ∈ (minpoly ℤ q).aroots ℂ := mem_aroots.mpr ⟨minpoly.ne_zero hi,minpoly.aeval ℤ q⟩
  exact hq.trans_le ((le_max_right _ _).trans
    (Multiset.mem_le_prod_of_one_le (fun z : ℂ => le_max_left (1:ℝ) ‖z‖) hm))

theorem polyMeasure_mul (p s : ℤ[X]) :
    polyMeasure (p*s) = polyMeasure p * polyMeasure s := by
  rw [polyMeasure,Polynomial.map_mul,mahlerMeasure_mul]
  rfl

theorem polyMeasure_one (hp : p ≠ 0) : 1 ≤ polyMeasure p :=
  one_le_mahlerMeasure_of_ne_zero hp

theorem mass_le_polyMeasure (hi : IsIntegral ℤ q) (hq : q ∈ p.aroots ℂ) :
    mass q ≤ polyMeasure p := by
  obtain ⟨hp,he⟩ := mem_aroots.mp hq
  obtain ⟨s,rfl⟩ := minpoly.isIntegrallyClosed_dvd hi he
  have hs : s ≠ 0 := right_ne_zero_of_mul hp
  rw [←polyMeasure_minpoly hi,polyMeasure_mul]
  exact le_mul_of_one_le_right (zero_le_one.trans (polyMeasure_one (minpoly.ne_zero hi)))
    (polyMeasure_one hs)

theorem monic_outside (hp : p.Monic) (hm : 1 < polyMeasure p) :
    ∃ z ∈ p.aroots ℂ, 1 < ‖z‖ := by
  by_contra! h
  rw [monic_product hp] at hm
  apply hm.ne'
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
  exact max_eq_left (h z hz)

theorem expanding_iff_monic : ExpandingBound b ↔ MonicBound b := by
  constructor
  · intro h p hp hm
    obtain ⟨q,hq,hu⟩ := monic_outside hp hm
    have hi : IsIntegral ℤ q := ⟨p,hp,(mem_aroots.mp hq).2⟩
    exact (h q hu hi).trans (mass_le_polyMeasure hi hq)
  intro h q hq hi
  rw [←polyMeasure_minpoly hi]
  exact h _ (minpoly.monic hi) (by rw [polyMeasure_minpoly hi];exact outside_minpoly hi hq)

theorem monic_upper (h : MonicBound b) : b ≤ 2 := by
  have he : polyMeasure (X-C (2:ℤ)) = 2 := by
    rw [polyMeasure,Polynomial.map_sub,map_X,map_C,mahlerMeasure_X_sub_C]
    norm_num
  rw [←he]
  exact h _ (monic_X_sub_C _) (by rw [he];norm_num)

theorem polyMeasure_neg (p : ℤ[X]) : polyMeasure (-p) = polyMeasure p := by
  have he : polyMeasure (-1) = 1 := by
    rw [show (-1 : ℤ[X]) = C (-1) by simp,polyMeasure,map_C,mahlerMeasure_const]
    simp
  rw [←neg_one_mul p,polyMeasure_mul,he,one_mul]

theorem polynomial_iff_monic : PolynomialBound b ↔ MonicBound b := by
  constructor
  · exact fun h p hp => h p hp.ne_zero
  intro h p hp hm
  by_cases hu : 2 ≤ |p.leadingCoeff|
  · apply (monic_upper h).trans
    have hl : |(p.leadingCoeff : ℝ)| ≤ polyMeasure p := by
      rw [polyMeasure_product]
      apply le_mul_of_one_le_right (abs_nonneg _)
      exact one_le_prod_max_one_norm_roots _
    exact le_trans (by exact_mod_cast hu) hl
  have hl := Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  have he : p.leadingCoeff = 1 ∨ p.leadingCoeff = -1 :=
    abs_eq_abs.mp (show |p.leadingCoeff| = |(1:ℤ)| by rw [abs_one];omega)
  rcases he with he|he
  · exact h p (Monic.def.mpr he) hm
  have hn : (-p).Monic := Monic.def.mpr (by rw [leadingCoeff_neg,he,neg_neg])
  rw [←polyMeasure_neg] at hm ⊢
  exact h _ hn hm

theorem expanding_iff_polynomial : ExpandingBound b ↔ PolynomialBound b :=
  expanding_iff_monic.trans polynomial_iff_monic.symm

theorem nontorsion_mass (hq : q ≠ 0) (ht : ∀ n : ℕ, 0 < n → q^n ≠ 1)
    (hi : IsIntegral ℤ q) : 1 < mass q := by
  rw [←polyMeasure_minpoly hi]
  refine lt_of_le_of_ne (polyMeasure_one (minpoly.ne_zero hi)) ?_
  intro h
  have hm : q ∈ (minpoly ℤ q).aroots ℂ :=
    mem_aroots.mpr ⟨minpoly.ne_zero hi,minpoly.aeval ℤ q⟩
  obtain ⟨n,hn,he⟩ := pow_eq_one_of_mahlerMeasure_eq_one h.symm hq hm
  exact ht n hn he

theorem expanding_iff_nontorsion : ExpandingBound b ↔ NontorsionBound b := by
  constructor
  · intro h q hq ht hi
    rw [←polyMeasure_minpoly hi]
    apply expanding_iff_monic.mp h _ (minpoly.monic hi)
    rw [polyMeasure_minpoly hi]
    exact nontorsion_mass hq ht hi
  intro h q hq hi
  have h₀ : q ≠ 0 := fun he => by norm_num [he] at hq
  apply h q h₀ _ hi
  intro n hn he
  have h₁ := one_lt_pow₀ hq hn.ne'
  rw [←norm_pow,he,norm_one] at h₁
  exact lt_irrefl _ h₁

theorem lehmer_iff_polynomial : Lehmer ↔ PolynomialLehmer := by
  exact exists_congr fun _ => and_congr_right fun _ => expanding_iff_polynomial

theorem lehmer_iff_monic : Lehmer ↔ ∃ b : ℝ, 1 < b ∧ MonicBound b := by
  exact exists_congr fun _ => and_congr_right fun _ => expanding_iff_monic

theorem lehmer_iff_nontorsion : Lehmer ↔ ∃ b : ℝ, 1 < b ∧ NontorsionBound b := by
  exact exists_congr fun _ => and_congr_right fun _ => expanding_iff_nontorsion

theorem lehmer_nontorsion (h : Lehmer) :
    ∃ b : ℝ, 1 < b ∧ ∀ q : ℂ, q ≠ 0 → (∀ n : ℕ, 0 < n → q^n ≠ 1) →
      IsIntegral ℤ q → b ≤ mass q :=
  lehmer_iff_nontorsion.mp h

theorem lehmer_iff_mahler_measure :
    Lehmer ↔ ∃ b : ℝ, 1 < b ∧ ∀ p : ℤ[X], p ≠ 0 →
      1 < (p.map (algebraMap ℤ ℂ)).mahlerMeasure →
      b ≤ (p.map (algebraMap ℤ ℂ)).mahlerMeasure :=
  lehmer_iff_polynomial

theorem lehmer_iff_roots :
    Lehmer ↔ ∃ b : ℝ, 1 < b ∧ ∀ p : ℤ[X], p ≠ 0 →
      let M := |(p.leadingCoeff : ℝ)| * ((p.aroots ℂ).map (fun z => max (1:ℝ) ‖z‖)).prod
      1 < M → b ≤ M := by
  simp only [lehmer_iff_polynomial,PolynomialLehmer,PolynomialBound,polyMeasure_product]

/-- The original small-measure question has a negative answer exactly when there is a gap. -/
theorem lehmer_iff_no_approximation :
    Lehmer ↔ ¬ ∀ ε : ℝ, 0 < ε →
      ∃ p : ℤ[X], p.Monic ∧ 1 < polyMeasure p ∧ polyMeasure p < 1 + ε := by
  rw [lehmer_iff_monic]
  constructor
  · rintro ⟨b,hb,h⟩ h'
    obtain ⟨p,hp,hl,hu⟩ := h' (b-1) (by linarith)
    linarith [h p hp hl]
  intro h
  push Not at h
  obtain ⟨ε,hε,hu⟩ := h
  exact ⟨1+ε,by linarith,hu⟩

end ComplexGap

end Directions.Critical
