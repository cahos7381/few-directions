/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Specialization.TransferPowerDominant

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Specialization to integral powers of two preserving every fixed vanishing test. -/

namespace ComplexGap

namespace Transfer

open MvPolynomial

variable {d m n : ℕ} {q : Fin d → ℂ} {b : ℂ}

theorem eventually_nonzero {K : Type*} [Field K] [Algebra K ℂ] (hb : 1<‖b‖)
    (P : MvPolynomial (Fin d) K) (hP : P≠0) :
    ∀ᶠ n : ℕ in atTop,aeval (tuple b n) P≠0 := by
  let g := fun a => algebraMap K ℂ (P.coeff a)
  have hg : ∀ a∈P.support,g a≠0 :=
    fun a ha => fun he => (mem_support_iff.mp ha) ((algebraMap K ℂ).injective
      (he.trans (map_zero _).symm))
  have ht := eventually_separated hb (support_nonempty.mpr hP) hg (code_separates P.support)
  filter_upwards [ht] with n hn
  rw [aeval_def,eval₂_eq]
  simp_rw [term]
  exact hn

theorem power_specialize {K : Type*} [Field K] [Algebra K ℂ]
    (hi : AlgebraicIndependent K q) (hb : 1<‖b‖)
    (P : MvPolynomial (Fin d) K) :
    ∀ᶠ n : ℕ in atTop,aeval (tuple b n) P=0 ↔ aeval q P=0 := by
  by_cases h : P=0
  · simp [h]
  have hq : aeval q P≠0 := fun h₀ => h (hi (h₀.trans (map_zero _).symm))
  filter_upwards [eventually_nonzero hb P h] with n hn
  exact iff_of_false hn hq

def specialization (q : Fin d → ℂ) : MvPolynomial (Fin d) ℚ →+* ℂ :=
  (aeval q).toRingHom

def power_point (n : ℕ) (i : Fin d) := (2:ℂ)^(n*(n+1)^i.val)

def power_map (d n : ℕ) : MvPolynomial (Fin d) ℚ →+* ℂ :=
  specialization (power_point n)

theorem power_map_X (n : ℕ) (i : Fin d) :
    power_map d n (X i)=(2:ℂ)^(n*(n+1)^i.val) := aeval_X _ _

theorem power (hi : AlgebraicIndependent ℚ q) (P : MvPolynomial (Fin d) ℚ) :
    ∀ᶠ n in atTop,power_map d n P=0 ↔ specialization q P=0 :=
  power_specialize hi (by rw [Complex.norm_ofNat];exact one_lt_two : 1<‖(2:ℂ)‖) P

end Transfer

end ComplexGap

end Directions.Critical
