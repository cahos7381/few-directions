/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfFinite

/-!
# The loss permits a polynomial rank tolerance
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


def reserve (F H L n : ℕ) := F*(loss L n+2*(2*H))+1

theorem reserve_bound (F H L n : ℕ) :
    reserve F H L n ≤ (F*(100^2+2*(2*H))+1)*((L+1)^2*Angles.depth n^4) := by
  let m := (L+1)^2*Angles.depth n^4
  have hm : 1 ≤ m := by
    unfold m Angles.depth
    exact Nat.succ_le_of_lt (by positivity)
  have hw : width L n ≤ 100*(L+1)*Angles.depth n^2 := by
    rw [width,mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have hl : loss L n ≤ 100^2*m := by
    exact (Nat.pow_le_pow_left hw 2).trans_eq (by unfold m;ring)
  calc
    reserve F H L n = F*(loss L n+2*(2*H)*1)+1 := by rw [reserve,mul_one]
    _ ≤ F*(100^2*m+2*(2*H)*m)+m :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hl (Nat.mul_le_mul_left _ hm))) hm
    _ = _ := by unfold m;ring

theorem reserve_growth (F H k : ℕ) :
    ∃ N, ∀ n L, N ≤ n → (L+1)^(8*k) ≤ n → reserve F H L n^(2*k) ≤ n := by
  let C := F*(100^2+2*(2*H))+1
  obtain ⟨N,hN⟩ := log_growth (C^(4*k)) (16*k)
  refine ⟨N,fun n L hn hL => ?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (reserve F H L n^(2*k))^2 = reserve F H L n^(4*k) := by
      rw [←pow_mul,show 2*k*2=4*k by ring]
    _ ≤ (C*((L+1)^2*Angles.depth n^4))^(4*k) := Nat.pow_le_pow_left (reserve_bound ..) _
    _ = C^(4*k)*Angles.depth n^(16*k)*((L+1)^(8*k)) := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,show 2*(4*k)=8*k by ring,
        show 4*(4*k)=16*k by ring]
      ring
    _ ≤ n^2 := by rw [sq];exact Nat.mul_le_mul (hN _ hn).le hL

def TraceBound (P : Finset ℂ) (B : ℕ) :=
  ∀ U ⊆ P, General U → OnConic U → U.card ≤ B

/-- Polynomially remote hidden contacts are sparse, even if the rank
tolerance grows as a small power of the ambient size. -/
theorem packets_power (q D H k : ℕ) (hk : 0 < k) :
    ∃ J, ∀ {P : Finset ℂ} {B R L : ℕ},
      Rank.Projection.Clean P → LineBound P B → TraceBound P B →
      (lines P).card ≤ D*P.card → P.card ≤ R^k →
      (L+1)^(8*k) ≤ P.card → (B+1)^J < P.card →
      q*(packets P L H R).card < P.card^2 := by
  obtain ⟨F,G,_,hG,h⟩ := packets_sparse q D H
  obtain ⟨N,hN⟩ := reserve_growth F H k
  refine ⟨max N ((F+G)*(2*k)),?_⟩
  intro P B R L hc hb hg hd hr hL hn
  have hn₀ : 0 < P.card := by omega
  have hb' := positive_bound hb hn₀
  have hn' : N ≤ P.card :=
    ((Nat.lt_pow_self (n:=N) (show 1 < B+1 by omega)).le.trans
      (Nat.pow_le_pow_right (by omega) (le_max_left ..))).trans hn.le
  let S := max ((B+1)^(F+G)) (reserve F H L P.card)
  have hS : S^(2*k) ≤ P.card := by
    unfold S
    rcases max_choice ((B+1)^(F+G)) (reserve F H L P.card) with ht|ht
    · rw [ht,←pow_mul]
      exact (Nat.pow_le_pow_right (by omega) (le_max_right ..)).trans hn.le
    rw [ht]
    exact hN _ _ hn' hL
  rw [pow_mul,sq] at hS
  have ht : F*(B+1)^G < S := by
    apply lt_of_lt_of_le _ (le_max_left ..)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (by omega)) (by positivity)
  have he : SmallTraces P S F := fun _ hu h₀ ho => lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (((hg _ hu h₀ ho).trans (Nat.le_succ _)).trans
      (Nat.le_self_pow hG.ne' _))) ht
  exact h hc hb hd ((Nat.le_pow hk).trans hS)
    ((Nat.pow_le_pow_iff_left hk.ne').mp (hS.trans hr)) ht he
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..))

end Directions.BandGap.Lift.Shelves
