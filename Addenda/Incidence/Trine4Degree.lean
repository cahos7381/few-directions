module

public import Addenda.Incidence.Trine4Repeat

/-!
# Exact degree bound for the lifted four terms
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

theorem peak_size (hd : 1 < J) (hx : x ∈ X) (ht : t ∈ Y) (he : E x t=J)
    (hy : y ∈ X) (hn : y ≠ x) (hf : 0 < E y t) : J=2 ∧ E y t=1 := by
  have hl : E y t < J := lt_of_le_of_ne
    ((single_le_sum (g.nn _ hy) ht).trans_eq (g.rows _ hy)) (g.simple hd hy hx hn ht · he)
  have hu := g.charge hx ht
  have hz (z) (hz : z ∈ (X.erase x).erase y) : (2:ℝ)^(E z t)=1 := by
    obtain ⟨hz₂,hz⟩ := mem_erase.mp hz
    obtain ⟨hz₁,hz⟩ := mem_erase.mp hz
    rw [g.third_zero hy hx hn ht hf (by omega) hz hz₂ hz₁,zpow_zero]
  have hm := mem_erase.mpr ⟨hn,hy⟩
  rw [he,←add_sum_erase _ _ hm,sum_congr rfl hz,sum_const,card_erase_of_mem hm,card_erase_of_mem hx,
    g.four] at hu
  have hw := zpow_le_zpow_right₀ (show (1:ℝ)≤2 by norm_num) (show E y t+1 ≤ J by omega)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at hw
  by_contra! h
  have hv := zpow_le_zpow_right₀ (show (1:ℝ)≤2 by norm_num) (show (3:ℤ) ≤ J by omega)
  norm_num at hv hu
  linarith

theorem degree : J=1 ∨ J=2 := by
  have hl := g.live
  by_cases h : 1 < J
  · obtain ⟨x,hx,_,_,_,⟨t,ht,he⟩,_⟩ := g.two_rows
    obtain ⟨y,hy,hn,hf⟩ := g.partner hx ht (by omega)
    exact Or.inr (g.peak_size h hx ht he hy hn hf).1
  exact Or.inl (by omega)

end Layout

end Four

end Trine

end Trace

end Directions
