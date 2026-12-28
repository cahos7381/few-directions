module

public import Directions.NearMinimum.SpreadSparse

/-!
# A direction bound involving the maximum number of points on a conic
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

theorem small_parameter (hr : r ≤ n) (hm : n ≤ m) (hg : 0<g)
    (he : r < 8*(g*h)) (q : ℕ) :
    n^2*r^3 ≤ 256*g^4*m^3*h^2*(n+r*q) := by
  by_cases hp : 0<n
  · calc
      _ = n^2*r^2*r := by ring
      _ ≤ n^2*(8*(g*h))^2*n := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he.le 2)) hr
      _ = 64*g^2*n^3*h^2*1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hg (by decide)))
        (Nat.pow_le_pow_left hm _))) (by omega)
  rw [show n=0 by omega]
  simp

theorem small_bound (hr : 0<r) (ht : r*n ≤ 2*g*N) (hn : N ≤ r*n) (hl : L*r ≤ 8*m*(g*h))
    (hb : N^2 ≤ m*L^2*(N + r*(r-1)*q)) :
    n^2*r^3 ≤ 256*g^4*m^3*h^2*(n+r*q) := by
  have hf : N + r*(r-1)*q ≤ r*(n+r*q) := by
    linarith only [hn,Nat.mul_le_mul_right q (Nat.mul_le_mul_left r (Nat.sub_le r 1))]
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    _ = (r*n)^2*r^2 := by ring
    _ ≤ (2*g*N)^2*r^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2)
    _ = (2*g)^2*N^2*r^2 := by ring
    _ ≤ (2*g)^2*(m*L^2*(r*(n+r*q)))*r^2 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ hf)))
    _ = (2*g)^2*m*(L*r)^2*(r*(n+r*q)) := by ring
    _ ≤ (2*g)^2*m*(8*m*(g*h))^2*(r*(n+r*q)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2))
    _ = _ := by ring

theorem Diagram.sparse (a : Diagram P I) (ho : O ⊆ P) (hg : 0<g)
    (hr : I.card ≤ O.card) (hm : O.card ≤ m) (ht : D.card ≤ m)
    (he : ∀ i ∈ I, V i ⊆ O) (hu : a.Clean V)
    (hs : ∀ i ∈ I, ∀ p ∈ V i, ∀ x ∈ (a.d i).pts, slope p x ∈ D)
    (hv : I.card*O.card ≤ g*mass I V) (hh : 0<h) (hc : Stabbing I a.d O h)
    (hq : 1 ≤ q) (hcap : ∀ X ⊆ P, OnConic X → X.card ≤ q+3) :
    O.card^2*I.card^3 ≤ 256*g^4*m^3*h^2*(O.card+I.card*q) := by
  by_cases hl : I.card < 8*(g*h)
  · exact small_parameter hr hm hg hl _
  have h₁ : 0<g*h := by positivity
  have hp : 0<I.card := by omega
  obtain ⟨L,hL,hb,hw⟩ := block_length hp (hr.trans hm) h₁
  let U := nearby D V a.d L
  have he' : ∀ i ∈ I, U i ⊆ V i := fun _ _ => filter_subset ..
  have hu' : a.Clean U := fun i hi p hp => hu _ hi _ (he' i hi hp)
  have hd : 4*(D.card/L)*(g*h) ≤ I.card :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_le_div_right ht))).trans hw
  have hy := a.enough ho hL he hu hs hc
  have hd' : I.card*O.card ≤ 2*g*mass I U := by
    unfold U
    linarith only [Nat.mul_le_mul_left g hy,hv,Nat.mul_le_mul_right O.card hd,
      Nat.mul_le_mul_right O.card (le_of_not_gt hl),Nat.zero_le (I.card*O.card)]
  have hm' : mass I U ≤ I.card*O.card := sum_le_card_nsmul _ _ _ fun _ hi =>
    card_le_card ((he' _ hi).trans (he _ hi))
  exact small_bound hp hd' hm' hb ((a.quadratic hu' hq (a.thin_of_limit hu' hcap)).trans
    (Nat.mul_le_mul_right _ ((a.small_palette D V hL).trans (Nat.mul_le_mul_right _ ht))))

end Spread

end Views

end Directions
