/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenOrbit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace ShortAsym

variable {S : Finset ℂ} {t c : ℝ}

theorem NoOpp.positive_mem (h : NoOpp S) (ht : 0 < t) (hx : x ∈ S)
    (hc : 0 < c) (hy : c • x ∈ arms t S) : c • x ∈ S := by
  rcases mem_arms.mp hy with he|he|⟨y,hy,he⟩
  · exact (smul_ne_zero hc.ne' (show x ≠ 0 from fun hu => h.zero (hu ▸ hx)) he).elim
  · exact he
  have hh : x = ((-t)/c) • y := by
    apply smul_right_injective ℂ hc.ne'
    dsimp only
    rw [he,smul_smul,mul_div_cancel₀ _ hc.ne']
  exact (h _ hy _ (div_neg_of_neg_of_pos (neg_neg_of_pos ht) hc) (hh ▸ hx)).elim

theorem NoOpp.fixed_zero (h : NoOpp S) (ht : 0 < t) (he : (arms t S).image F=arms t S) :
    F 0=0 :=
  (he ▸ (h.balanced ht).image F : Balanced (arms t S) (F 0)).unique (h.balanced ht)

theorem fixed_linear (hF : F 0=0) (z : ℂ) : F z = F.linear z := by
  rw [affine_linear,hF,add_zero]

theorem fixed_smul (hF : F 0=0) (c : ℝ) (z : ℂ) : F (c • z) = c • F z := by
  rw [fixed_linear hF,fixed_linear hF,map_smul]

theorem NoOpp.preserve (h : NoOpp S) (ht : 1 < t) (he : (arms t S).image F=arms t S)
    (hx : x ∈ S) : F x ∈ S := by
  have ht' := zero_lt_one.trans ht
  have h₀ := h.fixed_zero ht' he
  have hmem (z : ℂ) : F z ∈ arms t S ↔ z ∈ arms t S := by
    conv_lhs => rw [←he,mem_image]
    simp [F.injective.eq_iff]
  let B := S.filter fun z => F z ∉ S
  by_contra hn
  obtain ⟨u,hu,hm⟩ := B.exists_max_image (fun z => ‖z‖) ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
  obtain ⟨hu,hv⟩ := mem_filter.mp hu
  have hnu : u ≠ 0 := fun hh => h.zero (hh ▸ hu)
  have hP : F u ∈ arms t S := (hmem _).mpr (mem_arms.mpr (Or.inr (Or.inl hu)))
  obtain ⟨v,hv',hf⟩ := ((mem_arms.mp hP).resolve_left
    (fun hh => hnu (F.injective (hh.trans h₀.symm)))).resolve_left hv
  have hh : 1 < t*t := one_lt_mul_of_lt_of_le ht ht.le
  have hh' := zero_lt_one.trans hh
  have hv₂ : (t*t) • v ∈ S := by
    have hg := (hmem _).mpr (mem_arms.mpr (Or.inr (Or.inr ⟨u,hu,rfl⟩)))
    rw [fixed_smul h₀,hf,smul_smul,neg_mul_neg] at hg
    exact h.positive_mem ht' hv' hh' hg
  have hhF : F ((t*t) • u) = (-t) • ((t*t) • v) := by
    rw [fixed_smul h₀,hf,smul_comm]
  have hu₂ : (t*t) • u ∈ S := by
    apply h.positive_mem ht' hu hh'
    exact (hmem _).mp (mem_arms.mpr (Or.inr (Or.inr ⟨_,hv₂,hhF⟩)))
  have hb : (t*t) • u ∈ B :=
    mem_filter.mpr ⟨hu₂,by rw [hhF];exact h _ hv₂ _ (neg_neg_of_pos ht')⟩
  have hl := hm _ hb
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh'] at hl
  exact (lt_mul_of_one_lt_left (norm_pos_iff.mpr hnu) hh).not_ge hl

theorem NoOpp.preserves (h : NoOpp S) (ht : 1 < t) (he : (arms t S).image F=arms t S) :
    S.image F = S := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact h.preserve ht he hx
  rw [card_image_of_injective _ F.injective]

theorem NoOpp.fixes_sum (h : NoOpp S) (ht : 1 < t) (he : (arms t S).image F=arms t S) :
    F (∑ z ∈ S, z) = ∑ z ∈ S, z := by
  have h₀ := h.fixed_zero (zero_lt_one.trans ht) he
  have hh := congrArg (fun Q : Finset ℂ => ∑ z ∈ Q, z) (h.preserves ht he)
  rw [sum_image F.injective.injOn,sum_congr rfl (fun z _ => fixed_linear h₀ z),←map_sum] at hh
  rw [fixed_linear h₀,hh]

end ShortAsym

end Directions.Critical
