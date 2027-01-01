/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Laurent.CGBoxBlock

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace PowerBox

/-- A convenient majorant for the size before the final interpolation. -/
def price (d B n : ℕ) := (n+1)^(B*n^d)

theorem price_bound {C s : ℕ} (hn : 0<n) :
    n*(C*n^d*n^(s*(C*n^d))) ≤ C * price d (d+1+s*C) n := by
  have ht : d+1+s*(C*n^d) ≤ (d+1+s*C)*n^d := by
    rw [add_mul (d+1),mul_assoc s]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (pow_pos hn _)) _
  calc
    _ = C*n^(d+1+s*(C*n^d)) := by rw [pow_add,pow_succ];ring
    _ ≤ _ := Nat.mul_le_mul_left C
      ((Nat.pow_le_pow_right hn ht).trans (Nat.pow_le_pow_left (Nat.le_succ _) _))

theorem blocks (hq : ∀ i, q i≠0) (hs : ∀ z∈S, Laurent q z.1) :
    ∃ C B : ℕ, 0<C ∧ 0<B ∧ ∀ n : ℕ, 0<n →
      ∃ H : Algebraic.Block S n, n*H.size ≤ C*price d B n := by
  obtain ⟨C,hC,h⟩ := outer hq hs
  refine ⟨C,d+1+S.card*C,hC,by omega,fun n hn => ?_⟩
  obtain ⟨U,h₁,h₀,hc,hh⟩ := h n hn
  obtain ⟨H,hH⟩ := block hn h₁ h₀ hc hh
  exact ⟨H,(Nat.mul_le_mul_left _ hH).trans (price_bound hn)⟩

theorem choose {B : ℕ} (d : ℕ) (hb : 0<B) (hk : 2≤k) :
    ∃ n : ℕ, 0<n ∧ price d B n ≤ 2^B*k ∧ k < price d B (n+1) := by
  let M := 2^B*k
  let P := fun i => price d B i ≤ M
  have h₁ : 1≤k := by omega
  have hk' : k ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have hp : P 1 := by
    unfold P price M
    rw [one_pow,mul_one]
    exact Nat.le_mul_of_pos_right _ h₁
  let n := Nat.findGreatest P M
  have hn : 1≤n := Nat.le_findGreatest (h₁.trans hk') hp
  refine ⟨n,hn,Nat.findGreatest_spec (h₁.trans hk') hp,?_⟩
  by_contra! h
  have hu : P (n+1) := h.trans hk'
  have hv : n+1 ≤ M := by
    exact (Nat.le_succ _).trans ((Nat.le_self_pow
      (Nat.mul_pos hb (pow_pos (Nat.succ_pos n) d)).ne' _).trans hu)
  exact Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self n) hv hu

end PowerBox

end ComplexGap


end Directions.Critical
