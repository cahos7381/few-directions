/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Orders.ExampleLaw

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace GrowthTypes

variable {r s : ℕ} {b t : Bool}

/-- The noncollinear external template already requires at least three points. -/
theorem external_three (ht : Admissible T) : 3 ≤ T.card := by
  obtain ⟨x,hx,y,hy,z,hz,hd⟩ := ht.triangle
  refine two_lt_card.mpr ⟨x,hx,y,hy,z,hz,?_,?_,?_⟩
  · intro h; subst y; simp [determinant] at hd
  · intro h; subst z; simp [determinant] at hd
  intro h; subst z; apply hd; unfold determinant; ring

/-- Full transcendence rank saturates the list of ratios from any fixed anchor. -/
theorem Data.full_pure (h : Data T p q) (ht : Admissible T)
    (hc : d+1 = T.card) : Pure T p q := by
  let U := (T.erase p).image fun z => p.2/z.2
  have hp := ht.external _ h.anchor
  have hu : Examples.factors q ⊆ U := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,hi⟩ := h.realized i
    have hn : z ≠ p := by
      intro hh
      subst z
      rw [div_self hp] at hi
      exact (Fibres.trans_infinite (h.independent.transcendental i)).ne_one hi.symm
    exact mem_image.mpr ⟨z,mem_erase.mpr ⟨hn,hz⟩,hi⟩
  have hu' : U.card ≤ (Examples.factors q).card := by
    refine card_image_le.trans ?_
    rw [Examples.factors_card h.independent,card_erase_of_mem h.anchor]
    omega
  have hu'' := eq_of_subset_of_card_le hu hu'
  intro z hz
  apply Examples.tied
  by_cases hh : z = p
  · subst z; exact Or.inl (div_self hp)
  apply Or.inr
  rw [hu'']
  exact mem_image_of_mem _ (mem_erase.mpr ⟨hh,hz⟩)

theorem Data.full_law (h : Data T p q) (ht : Admissible T)
    (hc : d+1 = T.card) (hl : Law T r b) : r = d ∧ b = true :=
  hl.unique (h.pure_law ht (h.full_pure ht hc))

/-- Only the upper half of the second law is needed for comparing exponents. -/
theorem Law.order_of_upper (h : Law T r b) {s : ℕ} (t : Bool)
    (up : ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, 2≤k →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A T:ℝ)^s*W k ≤ C*(k:ℝ)^s*factor t k) : r ≤ s := by
  by_contra! hr
  obtain ⟨c,hc,hl⟩ := h.lower
  obtain ⟨C,hC,hu⟩ := up
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 2).and
    (scale_small r (C^r/c^s) (by positivity) t)).exists
  obtain ⟨A,_,_,ha,ha'⟩ := hu k hk
  have hh := hl A (ha.symm ▸ hk)
  rw [ha] at hh
  have hw := zero_lt_one.trans_le (one_W k)
  have hb := zero_lt_one.trans_le (one_factor b k)
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh s)
    (show 0≤W k^r by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha' r)
    (show 0≤W k^s by positivity)
  simp only [mul_pow,←pow_mul] at h₁ h₂
  rw [Nat.mul_comm s r] at h₂
  have hv : factor b k ^ s * W k ^ r ≤ (C^r/c^s) * factor t k ^ r * W k ^ s := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0<(k:ℝ)^(r*s) by positivity)
    linarith only [h₁,h₂]
  apply hv.not_gt
  refine (mul_lt_mul_of_pos_right hk' (show 0<W k^s by positivity)).trans_le ?_
  rw [←pow_succ']
  exact (pow_le_pow_right₀ (one_W k) hr).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_factor b k)))

/-- Sharp minimum external point count, independent of any classification theorem. -/
theorem Law.card_minimum (hl : Law T s b) (ht : Admissible T) :
    max 3 (s+1) ≤ T.card := by
  have h₃ := external_three ht
  obtain ⟨p,hp,_⟩ := ht.triangle
  let D := T.card-1
  have hd : 1 ≤ D := by unfold D; omega
  have hc : D+1=T.card := by unfold D; omega
  obtain ⟨g,hg,h⟩ := height_rank_full ht.external hp hc
  have hh := hl.order_of_upper (s:=D) true (laurent_upper ht.external hp hd g hg h)
  omega

theorem real_example_iff (s r : ℕ) (b : Bool) :
    (∃ T : Finset Point, T.card = r ∧ RealModel.RealTemplate T ∧ (∀ z ∈ T, 0 < z.2.re) ∧
      Admissible T ∧ Law T s b) ↔ 1 ≤ s ∧ max 3 (s+1) ≤ r := by
  constructor
  · rintro ⟨T,rfl,_,_,ht,hl⟩
    exact ⟨hl.positive,hl.card_minimum ht⟩
  rintro ⟨hs,hr⟩
  cases b with
  | false =>
    obtain ⟨d,rfl⟩ : ∃ d, s=d+1 := ⟨s-1,by omega⟩
    exact mixed_example (by omega) (by omega)
  | true => exact pure_example hs (by omega) (by omega)

end GrowthTypes

end ComplexGap


end Directions.Critical
