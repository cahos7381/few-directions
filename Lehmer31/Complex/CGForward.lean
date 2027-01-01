/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGDirections

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Uniformity across all external configurations is the conjectural part. -/

def DirectionGap : Prop := ∃ C : ℝ, 0<C ∧ ∀ (T : Finset Point) (A : Finset ℂ),
  Admissible T → 2≤A.card → (A.card:ℝ) ≤ C * excess A T * cost A.card T.card

def TemplateGap (T : Finset Point) : Prop := ∃ C : ℝ, 0<C ∧ ∀ A : Finset ℂ,
  2≤A.card → (A.card:ℝ) ≤ C * excess A T * cost A.card T.card

theorem direction_of_affine (h : AffineGap) : DirectionGap := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun T A ht ha => ?_⟩
  obtain ⟨p,hp,hs⟩ := chart_active ht
  have hu := h _ A (excess A T) hs (by
    intro t hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    exact transversal_near ha ht.external hp hz)
  rwa [card_image_of_injOn (chart_injective (ht.external p hp) ht.external)] at hu

theorem direction_of_lehmer (h : Lehmer) : DirectionGap :=
  direction_of_affine (affine_of_lehmer h)

theorem fixed_growth {q : ℂ} (hq : q≠0) (hn : Infinite q) :
    ∃ a : ℝ, 1<a ∧ ∀ n : ℕ, a^n ≤ ((digits 2 q n).card:ℝ) := by
  by_cases hi : IsIntegral ℤ q
  · have hm : 1<mass q^2 := one_lt_pow₀ (nontorsion_mass hq hn hi) (by decide)
    exact ⟨_,(one_lt_inv₀ (MeasureGrowth.rate_pos _)).mpr (MeasureGrowth.rate_lt hm),
      value_count hi hm⟩
  exact ⟨2,by norm_num,fun n => by exact_mod_cast free_words hi n⟩

theorem fixed_template {T : Finset Point} (ht : Admissible T) : TemplateGap T := by
  obtain ⟨p,hp,hs⟩ := chart_active ht
  obtain ⟨g,hg,hn⟩ := hs.multiplier
  obtain ⟨a,ha,hw⟩ := fixed_growth (hs.regular g hg) hn
  have := budget_lower ha
  refine ⟨456*budget a,by linarith,fun A hA => ?_⟩
  have h := fixed_estimate (A:=A) (e:=excess A T) hs (by
    intro z hz
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hz
    exact transversal_near hA ht.external hp hw') hg ha hw
  rwa [card_image_of_injOn (chart_injective (ht.external p hp) ht.external)] at h

end ComplexGap

end Directions.Critical
