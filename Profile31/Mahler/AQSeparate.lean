/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQValues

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

/-- Isolate the distinguished embedding or the distinguished pair of
conjugate embeddings in the resultant product. -/
theorem separate (hq : IsAlgebraic ℚ q) (hx : x∈digits H q n) (hy : y∈digits H q n)
    (hne : x≠y) (S : Finset (ℚ⟮q⟯ →ₐ[ℚ] ℂ))
    (hs : ∀ σ∈S, ∀ z : ℚ⟮q⟯, ‖σ z‖=‖primary q z‖) :
    ((max 1 ‖q‖)^n)^S.card ≤
      ‖x-y‖^S.card * ((n:ℝ)*H)^((minpoly ℚ q).natDegree-S.card) * weightedMass q ^ n := by
  let := adjoin.finiteDimensional hq.isIntegral
  let f := fun σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ => max 1 ‖σ (gen q)‖
  have hm : weightedMass q = denom q * ((max 1 ‖q‖)^S.card * ∏ σ∈Sᶜ, f σ) := by
    have hf : (∏ σ∈S, f σ)=(max 1 ‖q‖)^S.card := by
      rw [←prod_const]
      exact prod_congr rfl fun σ hh => by unfold f;rw [hs σ hh,primary_eval,gen_map]
    rw [mass_formula hq,←prod_mul_prod_compl S f,hf]
  obtain ⟨g,hg,hz,hb⟩ := difference_poly hx hy
  let z := aeval (gen q) g
  change algebraMap ℚ⟮q⟯ ℂ z=x-y at hz
  have hz' : z≠0 := fun he => sub_ne_zero.mpr hne (hz.symm.trans (by rw [he,map_zero]))
  have hv : (∏ σ∈S, ‖σ z‖)=‖x-y‖^S.card := by
    rw [←prod_const]
    exact prod_congr rfl fun σ hh => by rw [hs σ hh,primary_eval,hz]
  have hn := norm_lower hq g hg hz'
  rw [←prod_mul_prod_compl S (fun σ => ‖σ z‖),hv] at hn
  have ht : (∏ σ∈Sᶜ, ‖σ z‖) ≤
      ((n:ℝ)*H)^((minpoly ℚ q).natDegree-S.card)*(∏ σ∈Sᶜ, f σ)^n := by
    have ht' : (∏ σ∈Sᶜ, ‖σ z‖) ≤ ∏ σ∈Sᶜ, ((n:ℝ)*H * (f σ)^n) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => hb σ)
    rwa [prod_mul_distrib,prod_const,card_compl,emb_card hq,prod_pow] at ht'
  have hu := hn.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity))
  have he := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ((max 1 ‖q‖)^n)^S.card)
  rw [hm]
  convert he using 1 <;> ring

theorem separate_one (hq : IsAlgebraic ℚ q) (hx : x∈digits H q n) (hy : y∈digits H q n)
    (hne : x≠y) :
    (max 1 ‖q‖)^n ≤ ‖x-y‖ * ((n:ℝ)*H)^((minpoly ℚ q).natDegree-1) * weightedMass q ^ n := by
  have hh := separate hq hx hy hne {primary q} (fun σ h _ => by rw [mem_singleton.mp h])
  rwa [card_singleton,pow_one,pow_one] at hh

theorem separate_two (hq : IsAlgebraic ℚ q) (hn : conj q ≠ q)
    (hx : x∈digits H q n) (hy : y∈digits H q n) (hne : x≠y) :
    ((max 1 ‖q‖)^n)^2 ≤ ‖x-y‖^2 * ((n:ℝ)*H)^((minpoly ℚ q).natDegree-2) * weightedMass q ^ n := by
  have hh := separate hq hx hy hne {mirror q,primary q} (by
    intro σ h z
    rcases mem_insert.mp h with h|h
    · rw [h,mirror_norm]
    rw [mem_singleton.mp h])
  rwa [card_pair (distinct hn)] at hh

end Height

end ComplexGap


end Directions.Critical
