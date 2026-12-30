/- Few Directions Project. Apache-2.0. -/
module

public import Directions.LocalHasse
public import Mathlib.Data.Nat.Multiplicity

/-!
# Uniform loss for Hasse differentiation

Choosing the order immediately below the ramification index makes the
error sublinear as soon as this index is sublinear.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace Directions.LocalHasse

variable {F : Type*} [Field F] {p e n : ℕ}

theorem choose_pow_le (hp : p.Prime) (j i : ℕ) (hi : p^j ≤ i) (hin : i ≤ n) :
    (i.choose (p^j)).factorization p ≤ Nat.log p n - j := by
  rw [Nat.factorization_choose hp hi (Nat.lt_succ_of_le (Nat.log_mono_right hin))]
  apply le_trans (b:= (Ico (j+1) (Nat.log p n + 1)).card)
  · apply card_le_card
    intro s hs
    obtain ⟨hs,hl⟩ := mem_filter.mp hs
    refine mem_Ico.mpr ⟨?_,(mem_Ico.mp hs).2⟩
    by_contra! he
    rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow p (show s ≤ j by omega)),zero_add] at hl
    exact (Nat.mod_lt _ (pow_pos hp.pos s)).not_ge hl
  rw [Nat.card_Ico]
  omega

namespace Gauge

variable (V : Gauge F)

theorem ge_intCast (u : ℤ) : V.ge 0 (u : F) := by
  cases u with
  | ofNat n =>
    change V.ge 0 (((n : ℤ) : F))
    rw [Int.cast_natCast]
    exact V.ge_natCast n
  | negSucc n =>
    rw [Int.cast_negSucc]
    simpa using V.ge_neg (V.ge_natCast (n+1))

theorem ord_pow {x : F} (hx : x ≠ 0) (j : ℕ) :
    V.ord (x^j) = V.ord x * (j:ℤ) := by
  induction j with
  | zero => rw [pow_zero,V.ord_one,Nat.cast_zero,mul_zero]
  | succ j ih =>
    rw [pow_succ,V.mul (pow_ne_zero j hx) hx,ih,Nat.cast_succ,mul_add,mul_one]

variable [CharZero F]

theorem ord_coprime (hp : p.Prime) (hv : 0 < V.ord (p:F)) (u : ℕ) (hu : ¬p ∣ u) :
    V.ord (u:F) = 0 := by
  have hu0 : (u:F) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hu (dvd_zero _))
  have h₁ := V.le_ord (V.ge_natCast u) hu0
  by_contra! h
  obtain ⟨r,s,hrs⟩ := (hp.coprime_iff_not_dvd.mpr hu).isCoprime
  have hr := V.ge_mul (V.ge_intCast r) (show V.ge 1 (p:F) from Or.inr (by omega))
  have hs := V.ge_mul (V.ge_intCast s) (show V.ge 1 (u:F) from Or.inr (by omega))
  have hg := V.ge_add hr hs
  have he : (r:F) * p + (s:F) * u = 1 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one] using
      congrArg (fun z : ℤ => (z:F)) hrs
  rw [he] at hg
  have hle := V.le_ord hg one_ne_zero
  rw [V.ord_one] at hle
  omega

theorem ord_natCast (hp : p.Prime) (hv : 0 < V.ord (p:F)) (u : ℕ) (hu : u ≠ 0) :
    V.ord (u:F) = V.ord (p:F) * ((u.factorization p):ℤ) := by
  obtain ⟨j,s,hs,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu p hp.ne_one
  have hs0 : s ≠ 0 := fun e => hs (e ▸ dvd_zero p)
  have hp0 : (p:F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Nat.cast_mul,Nat.cast_pow,V.mul (pow_ne_zero j hp0) (Nat.cast_ne_zero.mpr hs0),
    V.ord_coprime hp hv s hs,add_zero,V.ord_pow hp0,Nat.factorization_mul
      (pow_ne_zero j hp.ne_zero) hs0,add_apply,Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hs,add_zero]

end Gauge

theorem binomial (V : Gauge F) [CharZero F]
    (hp : p.Prime) (he : 0 < e) (hv : V.ord (p:F) = (e:ℤ)) (j : ℕ) :
    ∀ i : ℕ, p^j ≤ i → i ≤ n →
      (i.choose (p^j) : F) ≠ 0 ∧ V.ord (i.choose (p^j) : F) ≤ (↑(e*(Nat.log p n - j)) : ℤ) := by
  intro i hi hin
  have hc := (Nat.choose_pos hi).ne'
  refine ⟨Nat.cast_ne_zero.mpr hc,?_⟩
  rw [V.ord_natCast hp (by omega) _ hc,hv,← Nat.cast_mul]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (choose_pow_le hp j i hi hin))

theorem log_difference_le (hp : p.Prime) (he : 0 < e) (n : ℕ) :
    Nat.log p n - Nat.log p e ≤ 1 + Nat.log 2 (n/e) := by
  by_cases hn : Nat.log p n ≤ Nat.log p e + 1
  · omega
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  let j := Nat.log p n - (Nat.log p e + 1)
  have h₁ : p^j ≤ n/e := by
    apply (Nat.le_div_iff_mul_le he).mpr
    calc
      _ ≤ p^j * p^(Nat.log p e + 1) := Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self
        hp.one_lt e).le
      _ = p^(Nat.log p n) := by rw [← pow_add,show j + _ = Nat.log p n by unfold j; omega]
      _ ≤ _ := Nat.pow_log_le_self _ hn0
  have ht := (Nat.log_mono_right (b:=p) h₁).trans (Nat.log_anti_left (by decide : 1 < 2)
    hp.two_le)
  rw [Nat.log_pow hp.one_lt] at ht
  unfold j at ht
  omega

theorem loss_le (hp : p.Prime) (he : 0 < e) (n : ℕ) :
    p^(Nat.log p e) + e*(Nat.log p n - Nat.log p e) ≤ e*(2+Nat.log 2 (n/e)) := by
  calc
    _ ≤ e + e*(1+Nat.log 2 (n/e)) := Nat.add_le_add (Nat.pow_log_le_self _ he.ne')
      (Nat.mul_le_mul_left _ (log_difference_le hp he n))
    _ = _ := by rw [mul_add,mul_one,mul_add,mul_two]; omega

end Directions.LocalHasse
