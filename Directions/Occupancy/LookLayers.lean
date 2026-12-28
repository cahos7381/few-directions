module

public import Directions.Occupancy.LookBound

/-!
# Summing the weighted incidence bound over multiplicity intervals
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners

variable {I : Finset ℕ} {R : ℕ → Finset Key} {n q k T H U : ℕ} {i j : ℕ}

namespace Table

variable (a : Table I R n q)

theorem restricted {F : Finset ℂ} (ht : 0 < T) (ht' : T^2 ≤ I.card)
    (hf : F ⊆ a.lines) (hm : ∀ l ∈ F, T ≤ ST.degree a.points l) :
    T^2 * ST.inc a.points F ≤ 290 * I.card^2 := by
  apply (a.frequency ht hf hm).trans
  have h := Nat.mul_le_mul_right I.card ht'
  linarith

theorem layer (ht : 0 < T) (ht' : T^2 ≤ I.card) (hk : 0 < k) :
    T*k^2*a.energy (a.band T (8*T)) ≤
      8*T^2*I.card*(k^2*n+n^2) + 6960*k^3*I.card^2 := by
  let F := a.band T (8*T)
  have hs : F ⊆ a.lines := filter_subset ..
  have hf := a.restricted ht ht' hs (fun l hl => (mem_filter.mp hl).2.1)
  have he := a.energy_cap (U := 8*T) F (fun l hl => (mem_filter.mp hl).2.2.le)
  calc
    _ ≤ T*k^2*(8*T*a.across F) := Nat.mul_le_mul_left _ he
    _ = 8*T^2*(k^2*a.across F) := by ring
    _ ≤ 8*T^2*(I.card*(k^2*n+n^2)+3*k^3*ST.inc a.points F) :=
      Nat.mul_le_mul_left _ (a.across_sum hs hk)
    _ = 8*T^2*I.card*(k^2*n+n^2)+24*k^3*(T^2*ST.inc a.points F) := by ring
    _ ≤ 8*T^2*I.card*(k^2*n+n^2)+24*k^3*(290*I.card^2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hf) _
    _ = _ := by ring

/-- Multiply the multiplicity cutoff by eight and the sampling
denominator by four. Both error terms then decay by a factor of two. -/
theorem layers_aux (hH : H^2 ≤ I.card) (m : ℕ) (hm : H ≤ m+T) (ht : 0 < T)
    (hx : T ≤ 8*H) (hk : 0 < k) :
    T*k^2*a.energy (a.band T H) + 2*T^2*k^2*I.card*n ≤
      16*T*H*k^2*I.card*n + 16*T^2*I.card*n^2 + 13920*k^3*I.card^2 := by
  induction m generalizing T k with
  | zero =>
    rw [a.band_small (by omega : H ≤ T),mul_zero,zero_add]
    have h := Nat.mul_le_mul_right (2*T*k^2*I.card*n) hx
    apply le_trans _ (Nat.le_add_right ..)
    apply le_trans _ (Nat.le_add_right ..)
    linarith only [h]
  | succ m ih =>
    by_cases hc : H ≤ T
    · rw [a.band_small hc,mul_zero,zero_add]
      have h := Nat.mul_le_mul_right (2*T*k^2*I.card*n) hx
      apply le_trans _ (Nat.le_add_right ..)
      apply le_trans _ (Nat.le_add_right ..)
      linarith only [h]
    have h₁ := a.layer ht ((Nat.pow_le_pow_left (by omega : T ≤ H) 2).trans hH) hk
    have h₂ := ih (T := 8*T) (by omega) (by omega) (by omega) (k := 4*k) (by omega)
    have h₃ := Nat.mul_le_mul_left (T*k^2) (a.energy_part T H (8*T))
    have h₄ : 0 ≤ T^2*k^2*I.card*n := Nat.zero_le _
    linarith only [h₁,h₂,h₃,h₄]

theorem layers (hh : 0 < H) (hH : H^2 ≤ I.card) (hk : 0 < k) :
    k^2*a.energy (a.band 1 H) ≤
      16*H*k^2*I.card*n + 16*I.card*n^2 + 13920*k^3*I.card^2 := by
  have h := a.layers_aux hH H (T := 1) (by omega) (by decide) (by omega) hk
  simp only [one_pow,one_mul,mul_one] at h
  exact le_trans (Nat.le_add_right ..) h

end Table

end Views

end Directions
