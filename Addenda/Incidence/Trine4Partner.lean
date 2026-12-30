module

public import Addenda.Incidence.Trine4Pure

/-!
# A large entry needs a second positive entry in the same column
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

theorem charge (hx : x ∈ X) (ht : t ∈ Y) :
    (2:ℝ)^(E x t) ≤ ∑ y ∈ X.erase x, (2:ℝ)^(E y t) := by
  have he := g.eq _ ht
  rw [←add_sum_erase _ _ hx] at he
  have ha := congrArg (fun z : ℂ => ‖z‖) (eq_neg_of_add_eq_zero_left he)
  have hu (y) (hy : y ∈ X) : ‖C y * (-2:ℂ)^(E y t)‖ = (2:ℝ)^(E y t) := by
    rw [norm_mul,g.phase y hy,norm_zpow,norm_neg,Complex.norm_ofNat,one_mul]
  rw [hu x hx,norm_neg] at ha
  rw [ha]
  exact (norm_sum_le ..).trans (le_of_eq (sum_congr rfl fun y hy => hu y (mem_erase.mp hy).2))

theorem partner (hx : x ∈ X) (ht : t ∈ Y) (he : 1 < E x t) :
    ∃ y ∈ X, y ≠ x ∧ 0 < E y t := by
  have hd := g.charge hx ht
  by_contra! hn
  have hz (y) (hy : y ∈ X.erase x) : (2:ℝ)^(E y t)=1 := by
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    rw [le_antisymm (hn _ hy hne) (g.nn _ hy _ ht),zpow_zero]
  rw [sum_congr rfl hz,sum_const,card_erase_of_mem hx,g.four] at hd
  have ht' := zpow_le_zpow_right₀ (show (1:ℝ)≤2 by norm_num) (show (2:ℤ) ≤ E x t by omega)
  norm_num at hd ht'
  linarith

theorem pair (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (ht : t ∈ Y)
    (he : 0 < E x t) (hf : 0 < E y t) : peaks X E t={x,y} := by
  exact (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hx,he⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,hf⟩)) : ({x,y}:Finset ℂ) ⊆ peaks X E t)
    (by rw [card_pair hne];exact g.cut _ ht)).symm

theorem third_zero (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (ht : t ∈ Y)
    (he : 0 < E x t) (hf : 0 < E y t) (hz : z ∈ X) (h₁ : z ≠ x) (h₂ : z ≠ y) : E z t=0 := by
  refine le_antisymm (not_lt.mp ?_) (g.nn _ hz _ ht)
  intro h
  have ha : z ∈ peaks X E t := mem_filter.mpr ⟨hz,h⟩
  rw [g.pair hx hy hne ht he hf] at ha
  simp [h₁,h₂] at ha

end Layout

end Four

end Trine

end Trace

end Directions
