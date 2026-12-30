module

public import Lift30.Background.Orders.CotLowest
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic conjugates of a four-term cotangent identity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Cot

variable {N : ℕ} {g a b c d : ℂ}

/-- Raising all the arguments to the same invertible exponent preserves the identity. -/
theorem rel_power (hN : 0 < N) (hg : IsPrimitiveRoot g N)
    (ha : a^N = 1) (hb : b^N = 1) (hc : c^N = 1) (hd : d^N = 1)
    (r : rel a b c d = 0) {e : ℕ} (he : e.Coprime N) : rel (a^e) (b^e) (c^e) (d^e) = 0 := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨i,_,rfl⟩ := hg.eq_pow_of_pow_eq_one ha
  obtain ⟨j,_,rfl⟩ := hg.eq_pow_of_pow_eq_one hb
  obtain ⟨k,_,rfl⟩ := hg.eq_pow_of_pow_eq_one hc
  obtain ⟨l,_,rfl⟩ := hg.eq_pow_of_pow_eq_one hd
  let X : Polynomial ℚ := Polynomial.X
  let P := 2-X^i-X^j-X^k-X^l+X^i*X^j*X^k+X^i*X^j*X^l+X^i*X^k*X^l+
    X^j*X^k*X^l-2*X^i*X^j*X^k*X^l
  have eval (x : ℂ) : Polynomial.aeval x P = rel (x^i) (x^j) (x^k) (x^l) := by
    simp [P,X,rel,map_ofNat]
  have h : Polynomial.aeval g P = 0 := (eval g).trans r
  rw [← minpoly.dvd_iff,← Polynomial.cyclotomic_eq_minpoly_rat hg hN,
    Polynomial.cyclotomic_eq_minpoly_rat (hg.pow_of_coprime e he) hN,minpoly.dvd_iff,eval] at h
  simpa only [←pow_mul,mul_comm e] using h

theorem small_div {p : ℕ} (hp : p.Prime) : p ∣ 210 ↔ p ≤ 10 := by
  constructor
  · intro h
    rw [show 210 = 2*(3*(5*7)) by rfl,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul] at h
    rcases h with h|h|h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  intro h
  interval_cases p <;> first | decide | exact absurd hp (by decide)

/-- The first ten conjugates can be placed in an arithmetic progression with step
210 times a unit. This elementary CRT argument suffices for the ten monomials. -/
theorem conjugate_step (hN : 0 < N) : ∃ w : ℕ, w.Coprime N ∧
    ∀ j : ℕ, j < 10 → (1+210*w*j).Coprime N := by
  let S := N.primeFactors.filter fun p => 10 < p
  let M := ∏ p ∈ S, p
  have hM : Nat.Coprime 210 M := by
    apply Nat.Coprime.prod_right
    intro p h
    obtain ⟨hp,hl⟩ := mem_filter.mp h
    have hp := (Nat.mem_primeFactors.mp hp).1
    exact (hp.coprime_iff_not_dvd.mpr (fun hd => hl.not_ge ((small_div hp).mp hd))).symm
  obtain ⟨D,hD,he⟩ := Nat.chineseRemainder (hM.mul_left hM) 210 1
  obtain ⟨w,rfl⟩ := (hD.dvd_iff (dvd_mul_right 210 210)).mpr (dvd_refl 210)
  have hw : w ≡ 1 [MOD 210] := Nat.ModEq.mul_left_cancel' (by decide : 210 ≠ 0)
    (by simpa using hD)
  have large (p : ℕ) (hp : p.Prime) (hd : p ∣ N) (hl : 10 < p) : p ∣ M :=
    dvd_prod_of_mem (fun x => x) (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hN.ne'⟩,hl⟩)
  refine ⟨w,?_,?_⟩
  · apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro p hp hd hx
    apply hp.not_dvd_one
    rcases le_or_gt p 10 with hs|hl
    · exact (hw.dvd_iff ((small_div hp).mpr hs)).mp hx
    exact (he.dvd_iff (large p hp hd hl)).mp (dvd_mul_of_dvd_right hx _)
  intro j hj
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hd hx
  rcases le_or_gt p 10 with hs|hl
  · apply hp.not_dvd_one
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left ((small_div hp).mpr hs) w) j)).mpr hx
  have hl' := (((he.mul_right j).add_left 1).dvd_iff (large p hp hd hl)).mp hx
  have := Nat.le_of_dvd (by omega : 0 < 1+1*j) hl'
  omega


def test (a b c d : ℂ) (D : ℕ) (f : ℂ → ℂ) : ℂ :=
  2*f 1 - a*f (a^D) - b*f (b^D) - c*f (c^D) - d*f (d^D) +
  a*b*c*f ((a*b*c)^D) + a*b*d*f ((a*b*d)^D) + a*c*d*f ((a*c*d)^D) +
  b*c*d*f ((b*c*d)^D) - 2*a*b*c*d*f ((a*b*c*d)^D)

def terms (a b c d : ℂ) : Fin 10 → ℂ :=
  ![1,a,b,c,d,a*b*c,a*b*d,a*c*d,b*c*d,a*b*c*d]

def coeff (a b c d : ℂ) : Fin 10 → ℂ :=
  ![2,-a,-b,-c,-d,a*b*c,a*b*d,a*c*d,b*c*d,-(2*a*b*c*d)]

theorem test_sum (a b c d : ℂ) (D : ℕ) (f : ℂ → ℂ) :
    ∑ i, coeff a b c d i * f (terms a b c d i ^ D) = test a b c d D f := by
  simp [Fin.sum_univ_succ,coeff,terms,test]
  ring

theorem test_pow (a b c d : ℂ) (D j : ℕ) :
    test a b c d D (· ^ j) =
      rel (a^(1+D*j)) (b^(1+D*j)) (c^(1+D*j)) (d^(1+D*j)) := by
  simp only [test,rel,pow_add,pow_one,pow_mul,one_pow,mul_pow]
  ring

/-- Interpolation upgrades the ten conjugacies to the cancellation of every
subsum with a common 210th power, with no restrictions on the modulus. -/
theorem test_vanishes (hN : 0 < N) (hg : IsPrimitiveRoot g N)
    (ha : a^N = 1) (hb : b^N = 1) (hc : c^N = 1) (hd : d^N = 1)
    (r : rel a b c d = 0) (f : ℂ → ℂ) : test a b c d 210 f = 0 := by
  classical
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨w,hw,hw'⟩ := conjugate_step hN
  let F (i : Fin 10) := terms a b c d i ^ (210*w)
  have hv (j : ℕ) (hj : j < (univ.image F).card) : Moments.seq univ F (coeff a b c d) j = 0 := by
    have hn : j < 10 := hj.trans_le (card_image_le.trans (by simp))
    unfold Moments.seq F
    rw [test_sum a b c d (210*w) (· ^ j),test_pow]
    exact rel_power hN hg ha hb hc hd r (hw' j hn)
  obtain ⟨v,he⟩ : ∃ v, w*v ≡ 1 [MOD N] := by
    rcases (show N = 1 ∨ 1 < N by omega) with h|h
    · exact ⟨0,by simp [h,Nat.ModEq]⟩
    obtain ⟨v,_,hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hw h
    exact ⟨v,by simpa [Nat.ModEq,Nat.mod_eq_of_lt h] using hv⟩
  have h := Moments.all_functions (univ.image F) (fun i hi _ => mem_image_of_mem F hi) hv
    (fun z => f (z ^ v))
  rw [←test_sum]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  have ht : terms a b c d i ^ N = 1 := by
    fin_cases i <;> simp [terms,mul_pow,ha,hb,hc,hd]
  have hu : (terms a b c d i)^210 = F i ^ v := by
    obtain ⟨k,_,hk⟩ := hg.eq_pow_of_pow_eq_one (ξ := terms a b c d i) ht
    unfold F
    rw [←hk,←pow_mul,←pow_mul,←pow_mul,←pow_mod_orderOf g (k * 210),
      ←pow_mod_orderOf g (k * (210 * w * v)),←hg.eq_orderOf]
    apply congrArg (g ^ ·)
    change k * 210 ≡ k * (210 * w * v) [MOD N]
    simpa only [mul_one,mul_assoc] using ((he.symm.mul_left 210).mul_left k)
  simp only [hu]

end Cot

end Directions
