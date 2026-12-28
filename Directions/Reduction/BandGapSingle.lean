module

public import Directions.Reduction.BandGapGroup

/-!
# A single direction is a matching, with sharp quadratic cost two
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P S D W : Finset ℂ} {x y u v z : ℂ} {r s g w : ℝ} {a : ℕ}


variable {d : ℂ} {t : ℝ} {E : Finset (ℂ × ℂ)}

theorem mass_of_injection (f : ℂ × ℂ → ℂ)
    (hf : ∀ e ∈ E, f e ∈ P) (hi : Set.InjOn f (E : Set (ℂ × ℂ))) (z : ℂ → ℝ) :
    ∑ e ∈ E, z (f e) ^ 2 ≤ mass P z := by
  have hs : E.image f ⊆ P := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact hf e he
  unfold mass
  have hb := sum_le_sum_of_subset_of_nonneg (f := fun y => z y ^ 2) hs
    (fun _ _ _ => sq_nonneg _)
  rw [sum_image hi] at hb
  exact hb

theorem match_form (h : E ⊆ P ×ˢ P)
    (h₁ : Set.InjOn Prod.fst (E : Set (ℂ × ℂ))) (h₂ : Set.InjOn Prod.snd (E : Set (ℂ × ℂ))) (z : ℂ → ℝ) :
    form E z ≤ 4 * mass P z := by
  have ha := mass_of_injection Prod.fst (fun _ he => (mem_product.mp (h he)).1) h₁ z
  have hb := mass_of_injection Prod.snd (fun _ he => (mem_product.mp (h he)).2) h₂ z
  have hc : form E z ≤ ∑ e ∈ E, (2 * (z e.1)^2 + 2 * (z e.2)^2) := by
    refine sum_le_sum (fun e _ => ?_)
    linarith [sq_nonneg (z e.1 + z e.2)]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hc
  linarith

theorem one_label (hg : General P) (d : ℂ) (t : ℝ) (z : ℂ → ℝ) :
    form (edges P {d} t) z ≤ 4 * mass P z := by
  apply match_form (edges_subset ..)
  · rintro ⟨p,q⟩ he ⟨p',q'⟩ he' (h : p = p')
    subst p'
    obtain ⟨ha,hb⟩ := mem_edges.mp he
    obtain ⟨hc,hd⟩ := mem_edges.mp he'
    obtain ⟨⟨hp,hq,hpq⟩,_⟩ := mem_long.mp ha
    obtain ⟨⟨_,hq',hpq'⟩,_⟩ := mem_long.mp hc
    have hf : fan p q = fan p q' := by
      rw [fan,fan,code_sub_swap q p,code_sub_swap q' p]
      exact (mem_singleton.mp hb).trans (mem_singleton.mp hd).symm
    have hi := hg.fan_injective hp (erase_subset p P) (notMem_erase _ _)
    exact Prod.ext rfl (hi (mem_erase.mpr ⟨hpq.symm,hq⟩) (mem_erase.mpr ⟨hpq'.symm,hq'⟩) hf)
  · rintro ⟨p,q⟩ he ⟨p',q'⟩ he' (h : q = q')
    subst q'
    obtain ⟨ha,hb⟩ := mem_edges.mp he
    obtain ⟨hc,hd⟩ := mem_edges.mp he'
    obtain ⟨⟨hp,hq,hpq⟩,_⟩ := mem_long.mp ha
    obtain ⟨⟨hp',_,hpq'⟩,_⟩ := mem_long.mp hc
    have hf : fan q p = fan q p' := (mem_singleton.mp hb).trans (mem_singleton.mp hd).symm
    have hi := hg.fan_injective hq (erase_subset q P) (notMem_erase _ _)
    exact Prod.ext (hi (mem_erase.mpr ⟨hpq,hp⟩) (mem_erase.mpr ⟨hpq',hp'⟩) hf) rfl

theorem single_bound (hg : General P) (ha : 2 ≤ a) (d : ℂ) (t : ℝ) (z : ℂ → ℝ) :
    (1 - (a:ℝ)⁻¹) * form (edges P {d} t) z ≤ 2 * 2 * mass P z := by
  linarith [one_label hg d t z,
    mul_nonneg (inverse_bounds ha).1.le (form_nonneg (edges P {d} t) z)]

end BandGap

end Directions
