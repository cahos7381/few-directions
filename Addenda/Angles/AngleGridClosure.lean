module

public import Addenda.Angles.AngleGridSeparation

/-!
# Any smaller denominator prevents the lifted chain from closing
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}

variable {hn : 0<n} {N : ℕ} {z : Fin n → ℤ}

theorem replay_growth (hg : normalized (slot hn 0) (fractions N z))
    (h : ordered (hard n) (fractions N z)) (hN : 0<N) (hs : N<demand n)
    {i j k : ℕ} (hi : i≤n) (hj : j≤n) (hk : k≤n) (t : ℤ)
    (hw : 2*wave n k=wave n i+wave n j+t+margin n) :
    replay hn (fractions N z) i+replay hn (fractions N z) j+t+margin n <
      2*replay hn (fractions N z) k := by
  have hp := margin_pos hn
  have hm : margin n<1/(N:ℝ) := one_div_lt_one_div_of_lt (by exact_mod_cast hN)
    (by exact_mod_cast hs)
  have ht := h.separate (hard_normal hn) hg hN (slot hn k) (slot hn k) (slot hn i)
    (slot hn j) (t+⌊wave n i⌋+⌊wave n j⌋-2*⌊wave n k⌋) (by
      rw [hard_read hn hi,hard_read hn hj,hard_read hn hk]
      push_cast;linarith)
  push_cast at ht
  unfold replay
  linarith

theorem replay_overshoot (hg : normalized (slot hn 0) (fractions N z))
    (h : ordered (hard n) (fractions N z)) (hN : 0<N) (hs : N<demand n) (k : ℕ) :
    k≤n → 0<k → wave n k < replay hn (fractions N z) k := by
  have h0 := replay_zero hg
  induction k using Nat.twoStepInduction with
  | zero => omega
  | one =>
    intro hk _
    have ht := replay_growth hg h hN hs (Nat.zero_le n) (Nat.zero_le n) hk (3*jump n)
      (by rw [wave_first,wave_zero];ring)
    linarith [wave_first n,wave_zero n]
  | more k ih ih' =>
    intro hk _
    have ht := replay_growth hg h hN hs (i:=k+1) (j:=k) (by omega) (by omega)
      hk 0 (by rw [wave_step,Int.cast_zero];ring)
    have hi := ih' (by omega) (by omega)
    have hj : wave n k ≤ replay hn (fractions N z) k := by
      obtain rfl|hk' := Nat.eq_zero_or_pos k
      · exact h0.ge
      exact (ih (by omega) hk').le
    rw [Int.cast_zero] at ht
    linarith [wave_step n k]

theorem hard_lower (hg : normalized (slot hn 0) (fractions N z))
    (h : ordered (hard n) (fractions N z)) (hN : 0<N) : demand n ≤ N := by
  by_contra! hs
  exact (replay_overshoot hg h hN hs n le_rfl hn).ne (replay_last hg).symm

theorem hard_injective (hn : 0<n) : Function.Injective (hard n) := by
  by_contra hn'
  obtain ⟨N,hN,hb,z,hz,h⟩ := transfer_compress (slot hn 0) _ hn'
  rw [Fintype.card_fin] at hb
  have hg := h.normal (hard_normal hn) (normalize_eq_zero N z hz)
  exact (not_lt_of_ge (hard_lower hg (h.ordered (hard_normal hn) hg) hN))
    (hb.trans_lt (demand_ahead hn))

end AngleGrid

end Directions
