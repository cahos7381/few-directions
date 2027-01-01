/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeTriangle
public import Facets31.Multiplicative.UniformWulff

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

theorem axis_list (h : Base T p z) (hc : T.card=d+1) :
    ∃ Q : Fin d → ℂˣ, Wulff.Allowed (family T p z) Q := by
  have ht : (T.erase p).card=d := by rw [card_erase_of_mem h.first,hc];omega
  let f := equivFinOfCardEq ht
  let Q := fun w : T.erase p =>
    Units.mk0 (p.2/w.val.2) (div_ne_zero (h.ext _ h.first) (h.ext _ (mem_erase.mp w.property).2))
  refine ⟨Q ∘ f.symm,?_⟩
  intro g hg
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
  by_cases he : w=p
  · subst w
    exact Or.inl (div_self (h.ext _ h.first))
  let y : T.erase p := ⟨w,mem_erase.mpr ⟨he,hw⟩⟩
  exact Or.inr ⟨f y,by rw [Function.comp_apply,f.symm_apply_apply];rfl⟩

theorem shifts (h : Base T p z) (hc : T.card=d+1) :
    ∃ v : Fin (d-1) → ℂ, ∀ w∈T,twist p z w=0 ∨ ∃ i,twist p z w=v i := by
  have hn : z ≠ p := fun e => h.distinct (congrArg Prod.snd e.symm)
  have hs := mem_erase.mpr ⟨hn,h.second⟩
  have ht : ((T.erase p).erase z).card=d-1 := by
    rw [card_erase_of_mem hs,card_erase_of_mem h.first,hc]
    omega
  let f := equivFinOfCardEq ht
  refine ⟨fun i => twist p z (f.symm i),?_⟩
  intro w hw
  by_cases he : w=p
  · subst w
    exact Or.inl (by simp [twist_first h rfl])
  by_cases he' : w=z
  · subst w
    exact Or.inl (by simp [twist,bracket])
  let y : (T.erase p).erase z := ⟨w,mem_erase.mpr ⟨he',mem_erase.mpr ⟨he,hw⟩⟩⟩
  exact Or.inr ⟨f y,by dsimp only;rw [f.symm_apply_apply]⟩

theorem rank_le (h : Base T p z) (hc : T.card=d+1) (q : Fin r → ℂ) :
    rank T p z q ≤ d-1 := by
  obtain ⟨v,hv⟩ := shifts h hc
  have ht : Submodule.span (field q) (samples T p z : Set ℂ) ≤
      Submodule.span (field q) (Set.range v) := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    rcases hv w hw with he|⟨i,he⟩
    · rw [he];exact zero_mem _
    rw [he];exact Submodule.subset_span (Set.mem_range_self i)
  let K := field q
  have := FiniteDimensional.span_of_finite K (Set.finite_range v)
  refine (Submodule.finrank_mono ht).trans ((finrank_span_le_card (Set.range v)).trans ?_)
  rw [Set.toFinset_range]
  exact card_image_le.trans (by simp)


end Free

end Levels

end ComplexGap

end Directions.Critical
