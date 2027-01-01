/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridInput
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! A common modulus for all roots, including those in short intervals. -/

/-- For the difference from a chosen root, no prime can divide all three
of the modulus and the two resulting coefficients. -/
def Regular (m : ℕ) (A B : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → (p:ℤ) ∣ A → (p:ℤ) ∣ B → False

def Root (m : ℕ) (A B t : ℤ) : Prop :=
  (m:ℤ) ∣ t * (A*t+B)

/-- A compression by a common divisor of all parameters. -/
structure Reduced (M : ℕ) (A B : ℤ) : Prop where
  pos : 0 < M
  reg : Regular M A B
  free : ∀ p : ℕ, p.Prime → p^2 ∣ M → ¬ (p:ℤ) ∣ B

variable {m M g p : ℕ} {A B t s : ℤ}

theorem factor_out (hp : 0 < p) (m : ℕ) (A B t : ℤ) :
    Root (p^2*m) A (p*B) (p*t) ↔ Root m A B t := by
  have hne : (p:ℤ)^2 ≠ 0 := pow_ne_zero 2 (by omega)
  unfold Root
  rw [Nat.cast_mul,Nat.cast_pow,
    show (p:ℤ)*t*(A*(p*t)+p*B) = (p:ℤ)^2*(t*(A*t+B)) by ring,
    mul_dvd_mul_iff_left hne]

theorem prime_root (hp : p.Prime) (hd : p ∣ m) (hr : Regular m A B)
    (hb : (p:ℤ) ∣ B) (ht : Root m A B t) : (p:ℤ) ∣ t := by
  have pp := Nat.prime_iff_prime_int.mp hp
  have hv := (Int.natCast_dvd_natCast.mpr hd).trans ht
  rcases pp.dvd_or_dvd hv with h|h
  · exact h
  exact (pp.dvd_or_dvd ((dvd_add_left hb).mp h)).resolve_left
    (fun ha => hr p hp hd ha hb)

theorem common_dvd (hg : 0 < g) (hd : g^2 ∣ m) (hb : (g:ℤ) ∣ B)
    (hr : Regular m A B) (ht : Root m A B t) : (g:ℤ) ∣ t := by
  induction g using Nat.strong_induction_on generalizing m B t with
  | ind g ih =>
    by_cases he : g = 1
    · rw [he,Nat.cast_one]
      exact one_dvd _
    obtain ⟨p,hp,u,hu⟩ := Nat.exists_prime_and_dvd he
    subst g
    have hu : 0 < u := Nat.pos_of_mul_pos_left hg
    have hus : u < p*u := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hu
    rw [mul_pow] at hd
    obtain ⟨v,rfl⟩ := hd
    rw [Nat.cast_mul] at hb
    have hbp : (p:ℤ) ∣ B := (dvd_mul_right ..).trans hb
    have htp : (p:ℤ) ∣ t := prime_root hp
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans
        ((dvd_mul_right ..).trans (dvd_mul_right ..))) hr hbp ht
    obtain ⟨b,rfl⟩ := hbp
    obtain ⟨y,rfl⟩ := htp
    have hr' : Regular (u^2*v) A b := by
      intro q hq hqv ha hqb
      apply hr q hq _ ha (dvd_mul_of_dvd_right hqb _)
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right hqv _
    rw [mul_assoc] at ht
    have hnt : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [Nat.cast_mul,mul_dvd_mul_iff_left hnt]
    exact ih u hus hu (dvd_mul_right ..) ((mul_dvd_mul_iff_left hnt).mp hb)
      hr' ((factor_out hp.pos _ _ _ _).mp ht)

/-- Choose a maximal common square factor of the modulus whose root
divides the derivative. All solutions are in this one class. -/
theorem compress (hm : 0 < m) (hr : Regular m A B) :
    ∃ (g M : ℕ) (U : ℤ), 0 < g ∧ m = g^2*M ∧ B = g*U ∧ Reduced M A U ∧
      ∀ t : ℤ, Root m A B t ↔ ∃ s : ℤ, t = g*s ∧ Root M A U s := by
  let S := (range (m+1)).filter fun g : ℕ => g^2 ∣ m ∧ (g:ℤ) ∣ B
  have hone : 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by simp⟩
  let g := S.max' ⟨1,hone⟩
  have hg : 0 < g := le_max' S 1 hone
  obtain ⟨hgm,hd,hb⟩ := mem_filter.mp (max'_mem S ⟨1,hone⟩)
  change g^2 ∣ m at hd
  change (g:ℤ) ∣ B at hb
  have hdiv (t : ℤ) := common_dvd (t:=t) hg hd hb hr
  obtain ⟨M,hM⟩ := hd
  obtain ⟨U,hU⟩ := hb
  refine ⟨g,M,U,hg,hM,hU,⟨?_,?_,?_⟩,?_⟩
  · rw [hM] at hm
    exact Nat.pos_of_mul_pos_left hm
  · intro p hp hd ha hb
    apply hr p hp _ ha
    · rw [hU]
      exact dvd_mul_of_dvd_right hb _
    · rw [hM]
      exact dvd_mul_of_dvd_right hd _
  · intro p hp hd hb
    have hsq : (g*p)^2 ∣ m := by
      rw [mul_pow,hM]
      exact mul_dvd_mul_left _ hd
    have hi : g*p ∈ S := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hm
        ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hsq))),hsq,?_⟩
      rw [Nat.cast_mul,hU]
      exact mul_dvd_mul_left _ hb
    exact (Nat.not_lt_of_ge (show g*p ≤ g from le_max' S _ hi))
      (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hg)
  · intro t
    constructor
    · intro ht
      obtain ⟨s,rfl⟩ := hdiv t ht
      rw [hM,hU] at ht
      exact ⟨s,rfl,(factor_out hg _ _ _ _).mp ht⟩
    · rintro ⟨s,rfl,hs⟩
      rw [hM,hU]
      exact (factor_out hg _ _ _ _).mpr hs

end Directions.Grid
