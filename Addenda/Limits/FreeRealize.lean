module

public import Addenda.Limits.FreeExample

/-!
# Forced extra two, with all tangencies available
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}

open Spectrum Cardinal

def target (h : ℕ) := floorCount h + 2

theorem below (hh : 12 ≤ h) : target h < Triple.value h := by
  have ht := Triple.value_add h
  have hx := Numeric.choose (2*(h/4))
  have hs : 6*(2*(h/4)) ≤ (2*(h/4))^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold target floorCount
  omega

theorem tangent_classes (hh : 40 < h) (hv : Even h) (hy : Y ⊆ roots h) (Q : Independent Y) :
    (family h (axis Y) : Set (Set (Finset ℂ))) ⊆ Spectrum.classes (h+2) 4 (target h) ∧
    (family h (axis Y)).card = h/2 ∧
    Cardinal.mk (Spectrum.classes (h+2) 3 (target h)) = 𝔠 := by
  obtain ⟨hn,g⟩ := marked Q (by omega) hy
  have hp := outside g Q hv
  obtain ⟨hs,hc⟩ := direction_six_tangents hh hv hn hp
  rw [never g Q hv,card_empty] at hc
  have ht := new_three hh hv hn hp
  rw [exact_two hh hv hy Q] at hs ht
  exact ⟨hs,by omega,ht⟩

theorem threshold (hh : 985153127518560 < h) : 4912 < h / h.gcd conductor := by
  rw [Nat.lt_div_iff_mul_lt' (Nat.gcd_dvd_left ..)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_dvd
    (by decide : 0 < conductor) (Nat.gcd_dvd_right h _))) hh

theorem main (hh : 55000 ≤ h) (hv : Even h) (hy : Y ⊆ roots h) (Q : Independent Y) :
    Cardinal.mk (Spectrum.classes (h+2) 3 (target h)) = 𝔠 ∧
    (Spectrum.classes (h+2) 4 (target h)).Finite ∧
    h/2 ≤ (Spectrum.classes (h+2) 4 (target h)).ncard ∧
    (∃ P, innerPoints P = ∅ ∧ affineClass P ∈ Spectrum.classes (h+2) 4 (target h)) ∧
    ∀ d ≥ 5, Spectrum.classes (h+2) d (target h) = ∅ := by
  obtain ⟨hs,hc,h₁⟩ := tangent_classes (by omega) hv hy Q
  have hn : 55002 ≤ h+2 := by omega
  obtain ⟨hf,_,_,he⟩ := direction_six_transition hn h₁ (by simp [target])
    (by rw [Nat.add_sub_cancel];exact (below (by omega)).ne)
  have ht := Set.ncard_le_ncard hs hf
  rw [Set.ncard_coe_finset,hc] at ht
  exact ⟨h₁,hf,ht,direction_six_transfer hn h₁,he⟩

end Generic

end Trace

end Directions
