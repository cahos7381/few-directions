module

public import Lift30.Background.Orders.Ten28Extension

/-!
# An odd-order squaring automorphism and real fixed orbits
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.Ten28

variable {h : ℕ} {S : Finset (ℂ × ℂ)} {d e f D : ℂ}
variable {z w : ℂ} {σ : ℂ ≃+* ℂ}


def Square (h : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ z : ℂ, z^h = 1 → σ z = z^2

theorem square (ho : Odd h) : ∃ σ, Square h σ := by
  have hh := ho.pos
  let : NeZero h := ⟨hh.ne'⟩
  have hg := Apex.edge_root hh
  have hw : IsAlgebraic ℚ (Apex.edge h) :=
    IsAlgebraic.of_pow hh (by rw [hg.pow_eq_one]; exact isAlgebraic_one)
  have hm : minpoly ℚ (Apex.edge h) = minpoly ℚ (Apex.edge h ^ 2) :=
    (Polynomial.cyclotomic_eq_minpoly_rat hg hh).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat (hg.pow_of_coprime 2
        (Nat.coprime_two_left.mpr ho)) hh)
  obtain ⟨σ,hσ⟩ := extend hw hm
  refine ⟨σ,?_⟩
  intro z hz
  obtain ⟨k,_,rfl⟩ := hg.eq_pow_of_pow_eq_one hz
  rw [map_pow,hσ,←pow_mul,mul_comm 2 k,pow_mul]

theorem power (he : σ z = z^2) (k : ℕ) : (σ^k) z = z^(2^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,pow_one]; rfl
  | succ k ih => rw [pow_succ,RingAut.mul_apply,he,map_pow,ih,←pow_mul,pow_succ]

theorem reset (ho : Odd h) (hs : Square h σ) (hz : z^h = 1) :
    (σ^h.totient) z = z := by
  rw [power (hs z hz),pow_eq_pow_of_modEq (Nat.ModEq.pow_totient
    (Nat.coprime_two_left.mpr ho)) hz,pow_one]

theorem periodic_real {n : ℕ} (hn : 0 < n) (he : σ z = z^2)
    (hr : (σ^n) z = z) (hz : z ≠ 0) (hc : conj z = z) : z = 1 := by
  have hp := Nat.one_lt_two_pow hn.ne'
  have hg : z^(2^n-1) = 1 := by
    apply mul_right_cancel₀ hz
    rw [one_mul,←pow_succ,Nat.sub_add_cancel hp.le,←power he,hr]
  have ht : z^2 = 1 := by
    rw [sq]
    simpa only [hc] using unit_conj (norm_eq_one_of_pow_eq_one hg (Nat.sub_pos_of_lt hp).ne')
  apply σ.injective
  rw [map_one,he,ht]

end Directions.Ten28
