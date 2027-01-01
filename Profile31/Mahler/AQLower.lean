/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQDigits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

namespace Height

open MeasureGrowth.Alphabet Complex
variable {L : Type*} [Field L] {α x' y' : L} {K k m a : ℕ}

variable [Algebra ℚ L] {σ : Fin m → (L →ₐ[ℚ] ℂ)} {R : ℝ}

theorem rich_lower (φ : L →+* ℂ)
    (hs : Function.Injective (step σ α)) (hu : ∀ i, step σ α i≠0)
    (ha : ∀ i<a, ∀ j<a, i≠j → Apart α (i:L) (j:L)) :
    ∃ H : ℕ, ∀ H'≥H, ∀ n : ℕ, ((a:ℝ)*∏ i, ‖step σ α i‖)^n ≤
      ((digits H' (φ α) n).card:ℝ) := by
  by_cases hm : 0<m
  · obtain ⟨R,hr,K,hK⟩ := initial hs ha
    refine ⟨2*K+1,fun H' hH n => ?_⟩
    have hh := (hK.mul hu n).lower hr
    rw [box_size_complex φ] at hh
    apply (digits_multiple hm hh).trans
    exact_mod_cast (card_le_card (alphabet_mono hH) :
      (digits (2*K+1) (φ α) n).card ≤ (digits H' (φ α) n).card)
  have he : m=0 := by omega
  subst m
  refine ⟨2*a+1,fun H' hH n => ?_⟩
  obtain ⟨S,hS,hc,_⟩ := perturbations ha n
  have ht : a^n ≤ (box a α n).card := hc ▸ card_le_card hS
  rw [box_size_complex φ] at ht
  rw [prod_of_isEmpty,mul_one]
  exact_mod_cast ht.trans (card_le_card (alphabet_mono hH))

end Height

open MeasureGrowth.Alphabet

/-- Every algebraic parameter has one finite interval of digits that
realizes the full Mahler growth rate at all word lengths. -/
theorem digits_lower_algebraic (q : ℂ) (hq : IsAlgebraic ℚ q) :
    ∃ H : ℕ, ∀ H'≥H, ∀ n : ℕ, weightedMass q ^ n ≤ ((digits H' q n).card : ℝ) := by
  let := adjoin.finiteDimensional hq.isIntegral
  let α := Height.gen q
  let S := univ.filter (fun σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ => 1<‖σ α‖)
  let σ := fun i : Fin S.card => (S.equivFin.symm i).val
  have hs : Function.Injective (step σ α) := by
    intro i j he
    have hh : σ i=σ j := (adjoin.powerBasis hq.isIntegral).algHom_ext
      (by rw [adjoin.powerBasis_gen];exact he)
    exact S.equivFin.symm.injective (Subtype.ext hh)
  have hu (i : Fin S.card) : step σ α i≠0 := by
    have hh := (mem_filter.mp (S.equivFin.symm i).property).2
    exact norm_pos_iff.mp (zero_lt_one.trans hh)
  have hm : weightedMass q = (denom q:ℝ)*∏ i, ‖step σ α i‖ := by
    rw [Height.mass_formula hq]
    congr 1
    calc
      _ = ∏ τ∈S, ‖τ α‖ := by
        unfold S
        rw [prod_filter]
        apply prod_congr rfl
        intro τ _
        by_cases hh : 1 < ‖τ α‖
        · exact (max_eq_right hh.le).trans (ite_eq_left hh).symm
        exact (max_eq_left (le_of_not_gt hh)).trans (ite_eq_right hh).symm
      _ = ∏ i, ‖step σ α i‖ := by
        rw [prod_subtype S (p:=fun τ => τ∈S) (fun _ => Iff.rfl)]
        exact Fintype.prod_equiv S.equivFin _ _ (fun i => by simp [step,σ])
  have h := Height.rich_lower (algebraMap ℚ⟮q⟯ ℂ) hs hu
    (a:=denom q) (fun _ hi _ hj hne => Height.digit_apart hi hj hne)
  rw [hm]
  rwa [show algebraMap ℚ⟮q⟯ ℂ α=q from Height.gen_map _] at h

theorem digits_sandwich_algebraic (q : ℂ) (hq : IsAlgebraic ℚ q) :
    ∃ H : ℕ, ∀ H'≥H, ∀ n : ℕ,
      weightedMass q ^ n ≤ ((digits H' q n).card : ℝ) ∧
      ((digits H' q n).card:ℝ) ≤
        2+8*((n:ℝ)*H')^((minpoly ℚ q).natDegree)*weightedMass q^n := by
  obtain ⟨H,hH⟩ := digits_lower_algebraic q hq
  exact ⟨H,fun H' h n => ⟨hH _ h n,digits_upper_algebraic hq H' n⟩⟩

end ComplexGap


end Directions.Critical
