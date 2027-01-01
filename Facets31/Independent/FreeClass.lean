/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeZero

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
variable {b : Bool} {s : ℕ} {C : ℝ} {u : ℕ → ℕ}

theorem full_of_data (h : Data T p q) (he : ∀ z∈T,z.2≠0)
    (hz : z∈T) (hd : p.2≠z.2) (hc : T.card=d+1) (h₀ : 0<d) :
    Full T p z q := by
  let U := (T.erase p).image fun z => p.2/z.2
  have hp := he _ h.anchor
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
  refine ⟨⟨⟨he,h.anchor,hz,hd⟩,h₀,h.independent,h.realized⟩,?_⟩
  intro w hw
  by_cases hh : w=p
  · subst w;exact Or.inl (div_self hp)
  have hmem : p.2/w.2∈Examples.factors q := by
    rw [hu'']
    exact mem_image_of_mem _ (mem_erase.mpr ⟨hh,hw⟩)
  obtain ⟨i,_,hi⟩ := mem_image.mp hmem
  exact Or.inr ⟨i,hi.symm⟩

theorem full_of_top_order (ht : Admissible T) (hc : T.card=d+1) (hl : Law T d true) :
    ∃ (p z : Point) (q : Fin d → ℂ), Full T p z q := by
  obtain ⟨p,hp,z,hz,hi⟩ := ht.ratio
  have hd : p.2≠z.2 := fun he => hi.ne_one (by rw [he,div_self (ht.external _ hz)])
  obtain ⟨s,q,h⟩ := GrowthTypes.choose hp
  rcases h.dichotomy ht with ⟨_,hr⟩|⟨_,hr⟩
  · obtain rfl := (hr.unique hl).1
    exact ⟨_,_,_,full_of_data h ht.external hz hd hc hl.positive⟩
  have := (hr.unique hl).2
  contradiction

theorem other_zero (he : ∀ z∈T,z.2≠0) (hc : T.card=d+1) (hd : 1≤d)
    (hn : ¬(Admissible T ∧ Law T d true)) : limitAt T d 0 := by
  by_cases ht : Admissible T
  · obtain ⟨⟨s,b⟩,hl,_⟩ := unique_order ht
    change Law T s b at hl
    have hh := hl.card_minimum ht
    by_cases hs : s<d
    · exact strict_decay hl hs
    obtain rfl : s=d := by omega
    cases b
    · exact uncorrected hl
    exact (hn ⟨ht,hl⟩).elim
  exact inactive he ht hd


end Free

end Levels

end ComplexGap

end Directions.Critical
