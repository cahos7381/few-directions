module

public import Directions.Conic.JetMaximum

/-!
# Gluing two realizations with many common labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem overlap (hb : General B) (hd : codes B⊆codes P)
    (hx : x∈B) (hn : x∉P) :
    (P∩B).card ≤ (hits P x).card + (P \ B).card := by
  let U := (P∩B) \ hits P x
  have hs : U ⊆ B := sdiff_subset.trans inter_subset_right
  have hok (a : ℂ) (ha : a∈U) :
      ∃ b∈P \ B,code (a-x)=code (b-x) := by
    obtain ⟨hah,hh⟩ := mem_sdiff.mp ha
    obtain ⟨ha,ha'⟩ := mem_inter.mp hah
    have hne := ne_of_mem_of_not_mem ha hn
    have he := hd (code_sub_mem ha' hx hne)
    have h : ¬∀ b∈P,code (b-x)=code (a-x) → b=a :=
      fun h => hh (mem_hits.mpr ⟨ha,he,h⟩)
    push Not at h
    obtain ⟨b,hb',hc,hba⟩ := h
    refine ⟨b,mem_sdiff.mpr ⟨hb',?_⟩,hc.symm⟩
    intro hm
    exact hba (hb.fan_injective hx (erase_subset x B) (notMem_erase _ _)
      (mem_erase.mpr ⟨ne_of_mem_of_not_mem hb' hn,hm⟩) (mem_erase.mpr ⟨hne,ha'⟩) hc)
  have hi : Set.InjOn (fan x) ↑U :=
    hb.fan_injective hx hs (fun he => hn (mem_inter.mp (mem_sdiff.mp he).1).1)
  have hu : (U.image (fan x))⊆(P \ B).image (fan x) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,he⟩ := hok _ ha
    exact mem_image.mpr ⟨b,hb,he.symm⟩
  have hc := (card_le_card hu).trans card_image_le
  rw [card_image_of_injOn hi] at hc
  have hk := card_sdiff_add_card_inter (P∩B) (hits P x)
  have := card_le_card (show (P∩B)∩hits P x⊆hits P x from inter_subset_right)
  unfold U at hc
  omega

theorem complete.absorb (hc : complete P A) (hb : General B) (hd : codes B⊆codes P)
    (hl : 2*slack P+(P \ B).card < (P∩B).card) : B⊆A := by
  intro x hx
  by_cases he : x∈P
  · exact hc.sub he
  have hp := hc.gen.mono hc.sub
  have := overlap hb hd hx he
  exact (hc.2.2.2 _).mpr (threshold hp he (by omega))

end Jet

end Directions
