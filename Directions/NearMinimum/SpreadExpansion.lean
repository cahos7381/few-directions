module

public import Directions.NearMinimum.SpreadBound

/-!
# Concentration of genuine observation pairs or expansion of ordered triples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

def Expanded (m K r n : ℕ) : Prop :=
  m^2 ≤ (4*10^12)*K*r^2 ∨ m^2 ≤ (4*10^12)*K*n*r ∨
    m^18 ≤ ((4*10^12)*K)^9*n^5*r^16

theorem expansion_of_bound (h : m^2 ≤ 51200048*K*J*r^2)
    (hu : J ≤ 2*32768 ∨ J*r ≤ 2*32768*n ∨ J^9*r^2 ≤ (2*32768)^9*n^5) :
    Expanded m K r n := by
  rcases hu with h₁|h₂|h₃
  · left
    linarith only [h,Nat.mul_le_mul_left (K*r^2) h₁,Nat.zero_le (K*r^2)]
  · right;left
    linarith only [h,Nat.mul_le_mul_left (K*r) h₂,Nat.zero_le (K*r*n)]
  right;right
  calc
    m^18 = (m^2)^9 := by ring
    _ ≤ (51200048*K*J*r^2)^9 := Nat.pow_le_pow_left h 9
    _ = (51200048*K)^9*(J^9*r^2)*r^16 := by ring
    _ ≤ (51200048*K)^9*((2*32768)^9*n^5)*r^16 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ h₃)
    _ = ((51200048*(2*32768))*K)^9*n^5*r^16 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (by decide : 51200048*(2*32768) ≤ 4*10^12)) _))

/-- Only pairs included in the input relation are counted in the first case. -/
theorem Diagram.expansion (a : Diagram P I) (ho : O ⊆ P) (hn : 0<O.card)
    (hr : 0<I.card) (hs : ∀ i ∈ I, V i ⊆ O) (hu : a.Clean V)
    (hm : Plentiful (mass I V) I.card O.card) :
    (∃ z : Coeff, z ≠ 0 ∧ (mass I V)^3 < 128*I.card^2*O.card^2*joint a V (locus P z)) ∨
      Expanded (mass I V) (a.spectrum V).card I.card O.card := by
  by_cases hf : Diffuse a V O.card
  · right
    obtain ⟨J,hl,hj,hmain,hb⟩ := threshold hr hn (by decide : 10 ≤ 32768)
    have hr' := second_term hr (by decide : 10 ≤ 32768) (le_refl (100*O.card)) hj hmain
    exact expansion_of_bound (a.bound ho hn hr hs hu hf hm Rich.ninth (by decide) (by decide)
      (by decide) hl (by omega) hmain hr') hb
  left
  unfold Diffuse at hf
  push Not at hf
  exact hf

end Spread

end Views

end Directions
