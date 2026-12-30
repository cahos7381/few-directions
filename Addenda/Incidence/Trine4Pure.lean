module

public import Addenda.Incidence.Trine4Layout

/-!
# At least two rows are concentrated in one coordinate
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

theorem others_zero (hx : x ∈ X) (ht : t ∈ Y) (he : E x t=J) (hu : u ∈ Y) (hn : u ≠ t) :
    E x u=0 := by
  have hs := g.rows x hx
  rw [←add_sum_erase _ _ ht,he] at hs
  have hv := single_le_sum (f:=E x) (fun i h => g.nn x hx i (mem_erase.mp h).2)
    (mem_erase.mpr ⟨hn,hu⟩ : u ∈ Y.erase t)
  have := g.nn x hx _ hu
  omega

theorem force (hx : x ∈ X) (ht : t ∈ Y) (he : ∀ u ∈ Y, 0 < E x u → u=t) :
    E x t=J := by
  have hs := g.rows x hx
  have hz (u) (hu : u ∈ Y.erase t) : E x u=0 := by
    obtain ⟨hn,hu⟩ := mem_erase.mp hu
    exact le_antisymm (not_lt.mp (fun h => hn (he u hu h))) (g.nn _ hx _ hu)
  rwa [←add_sum_erase _ _ ht,sum_eq_zero hz,add_zero] at hs

theorem active (hx : x ∈ X) : ∃ t ∈ Y, 0 < E x t := by
  by_contra! hn
  have hs := sum_nonpos hn
  rw [g.rows _ hx] at hs
  exact g.live.not_ge hs

theorem pure_of_one (hx : x ∈ X) (hs : (support Y E x).card≤1) : ∃ t ∈ Y, E x t=J := by
  obtain ⟨t,ht,he⟩ := g.active hx
  have hh : t ∈ support Y E x := mem_filter.mpr ⟨ht,he⟩
  exact ⟨t,ht,g.force hx ht (fun u hu h => card_le_one.mp hs _ (mem_filter.mpr ⟨hu,h⟩) _ hh)⟩

theorem small_sum : (∑ x ∈ X, (support Y E x).card) ≤ 6 := by
  have he : (∑ x ∈ X, (support Y E x).card) = ∑ t ∈ Y, (peaks X E t).card := by
    simp only [peaks,support,card_filter]
    rw [sum_comm]
  rw [he]
  exact (sum_le_sum g.cut).trans (by simp [g.three])

theorem two_rows : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ (∃ t ∈ Y, E x t=J) ∧ (∃ u ∈ Y, E y u=J) := by
  let A := X.filter fun x => (support Y E x).card≤1
  have hh : 1 < A.card := by
    have hsub : A ⊆ X := filter_subset ..
    have hs := sum_sdiff (f:=fun x => (support Y E x).card) hsub
    have ha : (∑ x ∈ A, 1) ≤ ∑ x ∈ A, (support Y E x).card := by
      apply sum_le_sum
      intro x hx
      obtain ⟨t,ht,he⟩ := g.active (hsub hx)
      exact card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,he⟩⟩
    have hb : (∑ x ∈ X \ A, 2) ≤ ∑ x ∈ X \ A, (support Y E x).card := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hx,he⟩ := mem_sdiff.mp hx
      exact lt_of_not_ge fun h => he (mem_filter.mpr ⟨hx,h⟩)
    simp only [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset hsub,g.four] at ha hb
    have := g.small_sum
    omega
  obtain ⟨x,hx,y,hy,he⟩ := one_lt_card.mp hh
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact ⟨x,hx,y,hy,he,g.pure_of_one hx hx',g.pure_of_one hy hy'⟩

end Layout

end Four

end Trine

end Trace

end Directions
