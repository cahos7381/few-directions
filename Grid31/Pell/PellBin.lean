/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Pell.PellDivisors
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace Pell

/-- Record a sign and the dyadic scale of the square. The zero case
requires no extra value of the sign. -/
def band (z : ℤ) := (decide (0 ≤ z), Nat.log 2 (z.natAbs^2+1))

def bands (H : ℕ) := (univ : Finset Bool) ×ˢ range (Nat.log 2 (H^2+1)+1)

theorem mem_bands {H : ℕ} {z : ℤ} (hz : z.natAbs ≤ H) : band z ∈ bands H :=
  mem_product.mpr ⟨mem_univ _,mem_range.mpr <| Nat.lt_succ_of_le
    (Nat.log_mono_right (b:=2) (Nat.add_le_add_right (Nat.pow_le_pow_left hz 2) 1))⟩

theorem card_bands (H : ℕ) : (bands H).card = 2 * (Nat.log 2 (H^2+1)+1) := by
  rw [bands,card_product,card_range]
  rfl

theorem band_ratio {u v : ℤ} (he : band u = band v) : u.natAbs^2 ≤ 2*v.natAbs^2 := by
  have hl := congrArg Prod.snd he
  change Nat.log 2 (u.natAbs^2+1) = Nat.log 2 (v.natAbs^2+1) at hl
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u.natAbs^2+1)
  rw [hl,pow_succ 2] at hp
  have hh := Nat.pow_log_le_self 2 (show v.natAbs^2+1 ≠ 0 by omega)
  omega

theorem band_dist {u v : ℤ} (he : band u = band v) : 4*|u-v| ≤ |u+v| := by
  have hu : u.natAbs * 2 ≤ 3 * v.natAbs := by
    by_contra! h
    nlinarith [band_ratio he,Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)]
  have hv : v.natAbs * 2 ≤ 3 * u.natAbs := by
    by_contra! h
    nlinarith [band_ratio he.symm,Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)]
  have hs : (0 ≤ u) ↔ 0 ≤ v := by simpa [band] using congrArg Prod.fst he
  rw [le_abs,← Int.natCast_natAbs]
  rcases le_or_gt 0 u with h|h
  · left
    have h' := hs.mp h
    omega
  · right
    have h' := mt hs.mpr h.not_ge
    omega

theorem band_sq {u v : ℤ} (he : band u = band v) : 16 * (u-v)^2 ≤ (u+v)^2 := by
  have h := pow_le_pow_left₀ (show (0:ℤ) ≤ 4*|u-v| by positivity) (band_dist he) 2
  rw [mul_pow] at h
  simp only [← Int.natCast_natAbs,← Int.natCast_pow,← Int.natAbs_pow,
    Int.natAbs_of_nonneg (sq_nonneg (_ : ℤ))] at h
  exact h

end Pell

end Directions.Grid
