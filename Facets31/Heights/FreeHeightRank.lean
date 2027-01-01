/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeAllUpper
public import Facets31.FreeSpectrum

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

open GrowthTypes
variable {b : Bool} {s t : ℕ} {C : ℝ} {u : ℕ → ℕ}

theorem axes_card (hp : p∈T) (hne : p.2≠0)
    (hi : AlgebraicIndependent ℚ q) (hr : ∀ i, ∃ w∈T,p.2/w.2=q i) :
    d+1≤(heights T).card ∧ ((heights T).card=d+1 →
      ∀ w∈T,p.2/w.2=1 ∨ ∃ i,p.2/w.2=q i) := by
  let U := ((heights T).erase p.2).image fun y => p.2/y
  have hm : p.2∈heights T := mem_image_of_mem _ hp
  have hc := card_pos.mpr ⟨_,hm⟩
  have hu : Examples.factors q ⊆ U := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨w,hw,he⟩ := hr i
    have hn : w.2 ≠ p.2 := by
      intro hh
      rw [hh,div_self hne] at he
      exact (trans_infinite (hi.transcendental i)).ne_one he.symm
    exact mem_image.mpr ⟨w.2,mem_erase.mpr ⟨hn,mem_image_of_mem _ hw⟩,he⟩
  have h₁ := card_le_card hu
  have h₂ : U.card≤(heights T).card-1 :=
    card_image_le.trans_eq (card_erase_of_mem hm)
  rw [Examples.factors_card hi] at h₁
  refine ⟨by omega,fun ht w hw => ?_⟩
  have he := eq_of_subset_of_card_le hu (by rw [Examples.factors_card hi];omega)
  by_cases hh : w.2=p.2
  · exact Or.inl (by rw [hh,div_self hne])
  have hmem : p.2/w.2∈Examples.factors q := by
    rw [he]
    exact mem_image_of_mem _ (mem_erase.mpr ⟨hh,mem_image_of_mem _ hw⟩)
  obtain ⟨i,_,hi⟩ := mem_image.mp hmem
  exact Or.inr ⟨i,hi.symm⟩

theorem Axes.admissible (h : Axes T p z q) (hn : ¬Flat T) : Admissible T := by
  refine ⟨h.ext,?_,p,h.first,z,h.second,h.witness hn⟩
  let i : Fin d := ⟨0,h.pos⟩
  obtain ⟨w,hw,he⟩ := h.realized i
  exact ⟨_,h.first,_,hw,he.symm ▸ trans_infinite (h.independent.transcendental i)⟩

theorem rank_bound (ht : Admissible T) (hh : (heights T).card≤d+1)
    (hl : Law T s b) : s≤d := by
  obtain ⟨t,q,p,h,ho⟩ := GrowthTypes.classification ht
  obtain ⟨hc,hc'⟩ := axes_card h.anchor (ht.external _ h.anchor) h.independent h.realized
  rcases ho with ⟨_,hr⟩|⟨hn,hr⟩
  · have := (hl.unique hr).1
    omega
  have := (hl.unique hr).1
  by_contra! hs
  apply hn
  intro w hw
  apply Examples.tied
  rcases hc' (by omega) w hw with he|⟨i,he⟩
  · exact Or.inl he
  exact Or.inr (mem_image.mpr ⟨i,mem_univ _,he.symm⟩)

theorem at_top_order (ht : Admissible T) (hh : (heights T).card≤d+1)
    (hl : Law T d true) :
    (heights T).card=d+1 ∧ ∃ (p z : Point) (q : Fin d → ℂ), Full T p z q := by
  obtain ⟨p,hp,z,hz,hi⟩ := ht.ratio
  have hd : p.2≠z.2 := fun he => hi.ne_one (by rw [he,div_self (ht.external _ hz)])
  obtain ⟨s,q,h⟩ := GrowthTypes.choose hp
  rcases h.dichotomy ht with ⟨_,hr⟩|⟨_,hr⟩
  · obtain rfl := (hr.unique hl).1
    obtain ⟨hc,hc'⟩ := axes_card hp (ht.external _ hp) h.independent h.realized
    exact ⟨le_antisymm hh hc,p,z,q,⟨⟨ht.external,hp,hz,hd⟩,
      hl.positive,h.independent,h.realized⟩,hc' (le_antisymm hh hc)⟩
  have := (hr.unique hl).2
  contradiction


end Free

end Levels

end ComplexGap

end Directions.Critical
