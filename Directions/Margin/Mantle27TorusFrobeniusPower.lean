module

public import Directions.Margin.Mantle27TorusFrobenius

/-!
# An iterate of squaring is the identity modulo two
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Frobenius

variable {m : ℕ} (F : Frobenius m) {x y : ℂ}

theorem congr (hx : x ∈ cycl m) : ∃ c ∈ cycl m, F.φ x = x^2+2*c := by
  induction hx using Subring.closure_induction with
  | mem a ha =>
    have hr := Polar.half_sign F.odd.pos ((Directions.mem_roots F.period_pos).mpr ha)
    rw [F.on_root ha,pow_add]
    rcases hr with h|h
    · exact ⟨0,(cycl m).zero_mem,by rw [h];ring⟩
    exact ⟨-(a^2),(cycl m).neg_mem ((cycl m).pow_mem (Subring.subset_closure ha) _),by rw [h];ring⟩
  | zero => exact ⟨0,(cycl m).zero_mem,by simp⟩
  | one => exact ⟨0,(cycl m).zero_mem,by simp [F.one]⟩
  | add a b ha hb h₁ h₂ =>
    obtain ⟨c,hc,hc'⟩ := h₁
    obtain ⟨d,hd,hd'⟩ := h₂
    exact ⟨c+d-a*b,(cycl m).sub_mem ((cycl m).add_mem hc hd) ((cycl m).mul_mem ha hb),
      by rw [map_add,hc',hd'];ring⟩
  | neg a ha h =>
    obtain ⟨c,hc,hc'⟩ := h
    exact ⟨-c-a^2,(cycl m).sub_mem ((cycl m).neg_mem hc) ((cycl m).pow_mem ha _),
      by rw [map_neg,hc'];ring⟩
  | mul a b ha hb h₁ h₂ =>
    obtain ⟨c,hc,hc'⟩ := h₁
    obtain ⟨d,hd,hd'⟩ := h₂
    exact ⟨c*F.φ b+a^2*d,(cycl m).add_mem ((cycl m).mul_mem hc (F.mem hb))
      ((cycl m).mul_mem ((cycl m).pow_mem ha _) hd),by rw [F.scales ha,hc',hd'];ring⟩

theorem iter_mem (hx : x ∈ cycl m) (k : ℕ) : F.φ^[k] x ∈ cycl m := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact F.mem ih

theorem iter_scale (hx : x ∈ cycl m) (k : ℕ) (y : ℂ) :
    F.φ^[k] (x*y) = F.φ^[k] x * F.φ^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply',ih,F.scales (F.iter_mem hx k)]

theorem iter_add (x y : ℂ) (k : ℕ) :
    F.φ^[k] (x+y) = F.φ^[k] x + F.φ^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,map_add]

theorem iter_neg (x : ℂ) (k : ℕ) :
    F.φ^[k] (-x) = -F.φ^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,map_neg]

theorem iter_congr (hx : x ∈ cycl m) (k : ℕ) :
    ∃ c ∈ cycl m, F.φ^[k] x = x^(2^k)+2*c := by
  induction k with
  | zero => exact ⟨0,(cycl m).zero_mem,by simp⟩
  | succ k ih =>
    obtain ⟨c,hc,hc'⟩ := ih
    obtain ⟨d,hd,hd'⟩ := F.congr (F.iter_mem hx k)
    refine ⟨d+c*(F.φ^[k] x+x^(2^k)),(cycl m).add_mem hd ((cycl m).mul_mem hc
      ((cycl m).add_mem (F.iter_mem hx k) ((cycl m).pow_mem hx _))),?_⟩
    rw [Function.iterate_succ_apply',hd',hc',pow_succ 2 k,pow_mul]
    ring

theorem iter_root (hx : x^(2*m) = 1) (k : ℕ) :
    F.φ^[k] x = x^((m+2)^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,F.on_root (by rw [pow_right_comm,hx,one_pow]),
      pow_succ (m+2),pow_mul]

theorem periodic (hx : x ∈ cycl m) :
    F.φ^[Nat.totient (2*m)] x = x := by
  induction hx using Subring.closure_induction with
  | mem a ha =>
    have hc : (m+2).Coprime (2*m) := by
      apply Nat.Coprime.mul_right
      · rw [Nat.coprime_add_self_left,Nat.coprime_two_right]
        exact F.odd
      rw [Nat.coprime_self_add_left,Nat.coprime_two_left]
      exact F.odd
    have he := (Nat.ModEq.pow_totient hc).of_dvd (orderOf_dvd_of_pow_eq_one ha)
    rw [F.iter_root ha,← pow_mod_orderOf,he,pow_mod_orderOf,pow_one]
  | zero => exact Function.iterate_fixed (map_zero F.φ) _
  | one => exact Function.iterate_fixed F.one _
  | add _ _ _ _ h₁ h₂ => rw [F.iter_add,h₁,h₂]
  | neg _ _ h => rw [F.iter_neg,h]
  | mul _ _ ha _ h₁ h₂ => rw [F.iter_scale ha,h₁,h₂]

end Dyadic.Frobenius

end Directions.Biquad
