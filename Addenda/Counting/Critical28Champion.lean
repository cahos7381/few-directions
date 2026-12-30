module

public import Addenda.Counting.Critical28Factors

/-!
# Exact maximum and a strict factor of two for every k at least three
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

theorem power_slack (hk : 8≤k) : k≤2^(k-1-k/2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hl : k≤9
    · interval_cases k <;> decide
    have he := ih (k-2) (by omega) (by omega)
    rw [show k-1-k/2=(k-2-1-(k-2)/2)+1 by omega,pow_succ]
    omega

theorem half_words (hk : 8≤k) : 2^(k-1)≤(primitiveWords k).card := by
  have he : k*2^(k/2)≤2^(k-1) := by
    refine (Nat.mul_le_mul_right _ (power_slack hk)).trans ?_
    rw [←pow_add,show k-1-k/2+k/2=k-1 by omega]
  have hv := many_words (show 0<k by omega)
  rw [show (2:ℕ)^k=2^(k-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]] at hv
  omega

theorem strict (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hk : 3≤k) (hn : ¬Punctured T k) :
    2*(catalogue T).card < (primitiveWords k).card := by
  by_cases hl : k≤12
  · have := small_numbers hk hl
    have := price ht hr hw (by omega) hn
    have := reserve (show 0<k by omega)
    omega
  have hv := residual ht hr hw (by omega) hn
  have hs : (2:ℕ)^8*2^(k/3)≤(primitiveWords k).card := by
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (half_words (by omega))
  have hp : 0<(2:ℕ)^(k/3) := by positivity
  norm_num at hs
  omega

theorem optimum (ht : UnitSet T) (hr : RigidChoice T) (hk : 2*k=T.card+1)
    (hk' : 3≤k) :
    let M := (∑ e∈k.divisors, ArithmeticFunction.moebius e * 2^(k/e)).toNat
    (catalogue T).card≤M ∧ ((catalogue T).card=M ↔ Punctured T k) := by
  have hp : 0<k := by omega
  dsimp only
  rw [word_count hp,Int.toNat_natCast]
  by_cases hs : Punctured T k
  · rw [hs.card hp]
    exact ⟨le_rfl,iff_of_true rfl hs⟩
  have h := strict ht hr hk hk' hs
  exact ⟨by omega,iff_of_false (by omega) hs⟩

theorem three_exact (ht : UnitSet T) (hr : RigidChoice T) (hw : T.card=5)
    (hn : ¬Punctured T 3) : (catalogue T).card≤2 :=
  (price ht hr (by omega : 2*3=T.card+1) (by decide) hn).trans
    (by decide : totalBill 3≤2)

end Critical

end Bands
end Directions
