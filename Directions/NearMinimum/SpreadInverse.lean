module

public import Directions.NearMinimum.SpreadPrincipal

/-!
# A cubic stabbing criterion for sharp conic stability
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
    {d₁ : ℕ → Tri} {h : ℕ} {f : Form} {wgt : ℂ → ℕ}
    {g : ℕ}
    {F₀ : PlaneMap} {Z : Finset (Submodule ℝ ℂ)}

def available (O : Finset ℂ) (d₁ : ℕ → Tri) (i : ℕ) := O \ (d₁ i).pts

theorem Family.available (a : Family P I d₁) (hn : 6 ≤ O.card) :
    let V := Spread.available O d₁
    (∀ i ∈ I, V i ⊆ O) ∧ Legal I d₁ V ∧ I.card*O.card ≤ 2*mass I V := by
  refine ⟨fun _ _ => sdiff_subset,fun _ _ _ h => (mem_sdiff.mp h).2,?_⟩
  unfold mass
  rw [mul_sum,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i hi
  have hc := card_le_card (show O ∩ (d₁ i).pts ⊆ (d₁ i).pts from inter_subset_right)
  rw [Tri.card (a.valid _ hi)] at hc
  change O.card ≤ 2*(O \ (d₁ i).pts).card
  have h := card_sdiff_add_card_inter O (d₁ i).pts
  omega

theorem Family.sharp (a : Family P I d₁) (hp : General P) (hc : 2 ≤ c)
    (hn : 10^31*c^7 ≤ P.card) (hm : (lines P).card ≤ c*P.card)
    (hr : I.card ≤ P.card) (hh : 0<h) (hs : Stabbing I d₁ P h)
    (hl : 10^149*c^27*P.card^14*h^18 ≤ I.card^20) :
    ∃ U ⊆ P, OnConic U ∧ P.card ≤ U.card+2*(c-1) ∧
      ∀ B ⊆ P, OnConic B → 2*c+2 < B.card → B ⊆ U := by
  have hc' : 0<c := by omega
  have hn' := Nat.one_le_pow 7 c hc'
  have h₀ : 0<P.card := by omega
  obtain ⟨he,hu,hv⟩ := a.available (by omega : 6 ≤ P.card)
  refine a.inverse hp (by decide : 0<2) hc ?_ (by omega) hm hr he hu hv hh hs ?_
  · apply le_trans _ hn
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hc' (by decide))
  unfold Long
  linarith only [Nat.mul_le_mul_left (P.card^13) hl,
    show 0 < c^27*P.card^27*h^18 by positivity]

theorem cubic (hc : 2 ≤ c) (hb : 0<b) (hr : n ≤ b*r)
    (hn : 10^25*c^5*b^4*h^3 ≤ n) :
    10^149*c^27*n^14*h^18 ≤ r^20 := by
  have hp : 0<c := by omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 20)
  calc
    _ = (10^149*c^27*b^20*h^18)*n^14 := by ring
    _ ≤ (10^150*c^30*b^24*h^18)*n^14 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hp (by decide)))
        (Nat.pow_le_pow_right hb (by decide))))
    _ = (10^25*c^5*b^4*h^3)^6*n^14 := by ring
    _ ≤ n^6*n^14 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 6)
    _ = n^20 := by ring
    _ ≤ (b*r)^20 := Nat.pow_le_pow_left hr _
    _ = _ := mul_pow ..

end Spread

end Views

end Directions
