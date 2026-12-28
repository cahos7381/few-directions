module

public import Directions.Margin.Mantle27TorusKronecker

/-!
# A unit-circle element of a cyclotomic field has all conjugates of modulus one
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

open IntermediateField
open scoped ComplexConjugate

namespace Dyadic

variable {h : ℕ} {x z : ℂ}

theorem commute_conj (hh : 0 < h) (hz : z^h=1)
    (σ : ℚ⟮z⟯ →ₐ[ℚ] ℂ) (hx : x ∈ ℚ⟮z⟯) :
    ∃ y : ℚ⟮z⟯, (y:ℂ) = conj x ∧ σ y = conj (σ ⟨x,hx⟩) := by
  let K := ℚ⟮z⟯
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha =>
    obtain rfl := Set.mem_singleton_iff.mp ha
    let ζ : K := AdjoinSimple.gen ℚ a
    have hζ : ζ^h = 1 := by
      apply Subtype.ext
      change (algebraMap K ℂ) (ζ^h) = (algebraMap K ℂ) 1
      rw [map_pow,map_one]
      exact hz
    have hσ : (σ ζ)^h = 1 := by rw [← map_pow,hζ,map_one]
    refine ⟨ζ⁻¹,?_,?_⟩
    · exact Complex.inv_eq_conj (roots_unit hh ((Directions.mem_roots hh).mpr hz))
    rw [map_inv₀]
    exact Complex.inv_eq_conj (roots_unit hh ((Directions.mem_roots hh).mpr hσ))
  | algebraMap q =>
    refine ⟨algebraMap ℚ K q,?_,?_⟩
    · change (algebraMap K ℂ) (algebraMap ℚ K q) = _
      rw [← IsScalarTower.algebraMap_apply]
      simp
    change σ (algebraMap ℚ K q) = conj (σ (algebraMap ℚ K q))
    rw [σ.commutes]
    simp
  | add a b ha hb h₁ h₂ =>
    obtain ⟨u,hu,hu'⟩ := h₁
    obtain ⟨v,hv,hv'⟩ := h₂
    exact ⟨u+v,by rw [map_add,← hu,← hv]; rfl,by rw [map_add,hu',hv',← map_add,← map_add];rfl⟩
  | inv a ha h =>
    obtain ⟨u,hu,hu'⟩ := h
    exact ⟨u⁻¹,by rw [map_inv₀,← hu];rfl,by rw [map_inv₀,hu',← map_inv₀,← map_inv₀];rfl⟩
  | mul a b ha hb h₁ h₂ =>
    obtain ⟨u,hu,hu'⟩ := h₁
    obtain ⟨v,hv,hv'⟩ := h₂
    exact ⟨u*v,by rw [map_mul,← hu,← hv];rfl,by rw [map_mul,hu',hv',← map_mul,← map_mul];rfl⟩

theorem unit_cyclotomic (hh : 0 < h) (hz : z^h=1)
    (hx : x ∈ ℚ⟮z⟯) (hi : IsIntegral ℤ x) (hu : ‖x‖=1) :
    ∃ n : ℕ, 0 < n ∧ x^n = 1 := by
  let K := ℚ⟮z⟯
  let a : K := ⟨x,hx⟩
  have hK : IsAlgebraic ℚ z := IsAlgebraic.of_pow hh (by rw [hz];exact isAlgebraic_one)
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional
    hK.isIntegral
  have hn : a ≠ 0 := by
    intro he
    exact unit_ne hu (congrArg Subtype.val he)
  have hia : IsIntegral ℤ a := IsIntegral.tower_bot
    (algebraMap K ℂ).injective (show IsIntegral ℤ (algebraMap K ℂ a) from hi)
  have hσ (σ : K →ₐ[ℚ] ℂ) : ‖σ a‖ = 1 := by
    obtain ⟨b,hb,hb'⟩ := commute_conj hh hz σ hx
    have hbb : b=a⁻¹ := Subtype.ext (hb.trans (Complex.inv_eq_conj hu).symm)
    have hm : σ b = conj (σ a) := hb'
    have he : σ a * conj (σ a) = 1 := by
      rw [← hm,← map_mul,hbb,mul_inv_cancel₀ hn,map_one]
    have ht := congrArg norm he
    simp only [norm_mul,Complex.norm_conj,norm_one] at ht
    nlinarith [norm_nonneg (σ a)]
  obtain ⟨n,h₁,h₂⟩ := integral_unit_torsion hn hia hσ
  have he := congrArg (algebraMap K ℂ) h₂
  rw [map_pow,map_one] at he
  exact ⟨n,h₁,he⟩

end Dyadic

end Directions.Biquad
