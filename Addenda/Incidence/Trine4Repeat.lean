module

public import Addenda.Incidence.Trine4Partner

/-!
# Coincident pure rows force degree one
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ}
namespace Layout
variable (g : Layout X Y E J C ρ)
include g

theorem agrees (hx : x ∈ X) (hy : y ∈ X) (ht : t ∈ Y) (he : E x t=J) (hf : E y t=J)
    (hu : u ∈ Y) : E x u=E y u := by
  by_cases hun : u=t
  · rw [hun,he,hf]
  rw [g.others_zero hx ht he hu hun,g.others_zero hy ht hf hu hun]

theorem separated (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (ht : t ∈ Y)
    (he : E x t=J) (hf : E y t=J) (hu : u ∈ Y) (hn : u ≠ t) :
    (peaks X E u).card ≤ 1 := by
  have ha := g.others_zero hx ht he hu hn
  have hb := g.others_zero hy ht hf hu hn
  have hsub : ({x,y} : Finset ℂ) ⊆ X \ peaks X E u := by
    simp [insert_subset_iff,hx,hy,peaks,ha,hb]
  by_contra! h
  have hall := eq_of_subset_of_card_le hsub (by
    rw [card_sdiff_of_subset (show peaks X E u ⊆ X from filter_subset ..),g.four,card_pair hne]
    omega)
  apply g.varied _ hu (E x)
  intro z hz he' i hi
  have hz' : z ∈ X \ peaks X E u := mem_sdiff.mpr ⟨hz,fun H => (mem_filter.mp H).2.ne' he'⟩
  rw [←hall] at hz'
  rcases mem_insert.mp hz' with rfl|h'
  · rfl
  rw [mem_singleton.mp h',g.agrees hy hx ht hf he hi]

theorem simple (hd : 1 < J) (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    (ht : t ∈ Y) (he : E x t=J) (hf : E y t=J) : False := by
  have hs : ({x,y}:Finset ℂ) ⊆ X := insert_subset hx (singleton_subset_iff.mpr hy)
  obtain ⟨z,w,hzw,hw⟩ := card_eq_two.mp (show (X \ {x,y}).card=2 by
    rw [card_sdiff_of_subset hs,g.four,card_pair hne])
  have hz := mem_sdiff.mp (show z ∈ X \ {x,y} by rw [hw];simp)
  have hw' := mem_sdiff.mp (show w ∈ X \ {x,y} by rw [hw];simp)
  simp only [mem_insert,mem_singleton,not_or] at hz hw'
  have ht' (v) (hv : v ∈ X) (h₁ : v ≠ x) (h₂ : v ≠ y) : E v t=0 :=
    g.third_zero hx hy hne ht (by omega) (by omega) hv h₁ h₂
  have hz₀ := ht' z hz.1 hz.2.1 hz.2.2
  have hw₀ := ht' w hw'.1 hw'.2.1 hw'.2.2
  obtain ⟨u,hu,hu'⟩ := g.active hw'.1
  have hn : u ≠ t := fun h => hu'.ne' (h ▸ hw₀)
  have hsub : support Y E z ⊆ (Y.erase t).erase u := by
    intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨by rintro rfl;omega,hi⟩⟩
    rintro rfl
    have hg := g.separated hx hy hne ht he hf hi hn
    rw [g.pair hz.1 hw'.1 hzw hi hv hu',card_pair hzw] at hg
    omega
  obtain ⟨i,hi,hi'⟩ := g.pure_of_one hz.1 (le_trans (card_le_card hsub) (by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hn,hu⟩),card_erase_of_mem ht,g.three]))
  have hn' : i ≠ t := by rintro rfl;omega
  obtain ⟨v,hv,hvn,hv'⟩ := g.partner hz.1 hi (by omega)
  have hg := g.separated hx hy hne ht he hf hi hn'
  rw [g.pair hv hz.1 hvn hi hv' (by omega),card_pair hvn] at hg
  omega

end Layout

end Four

end Trine

end Trace

end Directions
