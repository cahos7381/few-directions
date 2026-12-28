module

public import Directions.Margin.Mantle27TorusFrobeniusPower

/-!
# Projective normalization without invoking a cyclotomic integer basis
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic

variable {m : ℕ} (F : Frobenius m) (M : Place) {a r z : ℂ}

include F in
theorem remove_two (ha : a ∈ cycl m) (hs : M.small a) :
    ∃ z ∈ cycl m, ¬M.small z ∧ ∃ b ∈ cycl m, a*z=2*b := by
  let N := 2^(Nat.totient (2*m))
  have hp : 0 < Nat.totient (2*m) := Nat.totient_pos.mpr F.period_pos
  have hn : 1 < N := one_lt_pow₀ (by decide) hp.ne'
  obtain ⟨c,hc,hc'⟩ := F.iter_congr ha (Nat.totient (2*m))
  rw [F.periodic ha] at hc'
  change a = a^N+2*c at hc'
  have hu : M.small (a^(N-1)) := by
    rw [show N-1=N-2+1 by omega,pow_succ]
    exact M.mul (O.pow_mem (cycl_le F.odd ha) _) hs
  refine ⟨1-a^(N-1),(cycl m).sub_mem (cycl m).one_mem ((cycl m).pow_mem ha _),
    M.nonzero_one_sub_of_small hu,c,hc,?_⟩
  rw [mul_sub,mul_one,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ N)]
  exact sub_eq_iff_eq_add'.mpr hc'

include F M in
theorem normalize_aux (n : ℕ) (hn : 0 < n) (hr : r ∈ cycl m) (hu : ¬M.small r)
    (ha : (n:ℂ)*r*z ∈ cycl m) :
    ∃ b ∈ cycl m, b ≠ 0 ∧ b*z ∈ cycl m ∧ (¬M.small (b*z) ∨ ¬M.small b) := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    have hb : (n:ℂ)*r ∈ cycl m := (cycl m).mul_mem (by simp) hr
    have hn' : (n:ℂ)*r ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') (M.outside_ne hu)
    by_cases hs : ¬M.small ((n:ℂ)*r*z)
    · exact ⟨_,hb,hn',ha,.inl hs⟩
    rcases Nat.even_or_odd n with he|ho
    · obtain ⟨k,hk⟩ := even_iff_two_dvd.mp he
      obtain ⟨b,hb,hb',c,hc,hc'⟩ := remove_two F M ha (of_not_not hs)
      apply ih k (by omega) (by omega) ((cycl m).mul_mem hr hb)
        (M.outside_mul (cycl_le F.odd hr) (cycl_le F.odd hb) hu hb')
      rw [hk,Nat.cast_mul,Nat.cast_ofNat] at hc'
      rw [show (k:ℂ)*(r*b)*z = c by linear_combination hc'/2]
      exact hc
    exact ⟨_,hb,hn',ha,.inr (M.outside_mul (by simp) (cycl_le F.odd hr)
      (M.nat_outside _ ho) hu)⟩

open IntermediateField

theorem clear_denominator (hm : Odd m)
    (hz : z ∈ ℚ⟮Directions.Apex.edge (2*m)⟯) :
    ∃ n : ℕ, 0 < n ∧ (n:ℂ)*z ∈ cycl m := by
  let w := Directions.Apex.edge (2*m)
  have hp : 0 < 2*m := Nat.mul_pos (by decide) hm.pos
  have hw : w^(2*m) = 1 := (Directions.Apex.edge_root hp).pow_eq_one
  have hi : IsAlgebraic ℚ w :=
    IsAlgebraic.of_pow hp (by rw [hw];exact isAlgebraic_one)
  change z ∈ (ℚ⟮w⟯).toSubalgebra at hz
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨1,by decide,by rw [Nat.cast_one,one_mul];exact Subring.subset_closure hw⟩
  | algebraMap q =>
    refine ⟨q.den,q.den_pos,?_⟩
    change (q.den:ℂ)*(q:ℂ) ∈ cycl m
    rw [Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast q.den_pos.ne')]
    simp
  | add a b _ _ ha hb =>
    obtain ⟨n,hn,hn'⟩ := ha
    obtain ⟨k,hk,hk'⟩ := hb
    refine ⟨n*k,Nat.mul_pos hn hk,?_⟩
    rw [Nat.cast_mul,show (n:ℂ)*k*(a+b) = k*(n*a)+n*(k*b) by ring]
    exact (cycl m).add_mem ((cycl m).mul_mem (by simp) hn') ((cycl m).mul_mem (by simp) hk')
  | mul a b _ _ ha hb =>
    obtain ⟨n,hn,hn'⟩ := ha
    obtain ⟨k,hk,hk'⟩ := hb
    refine ⟨n*k,Nat.mul_pos hn hk,?_⟩
    rw [Nat.cast_mul,mul_mul_mul_comm]
    exact (cycl m).mul_mem hn' hk'

include F M in
theorem normalize (hz : z ∈ ℚ⟮Directions.Apex.edge (2*m)⟯) :
    ∃ b ∈ cycl m, b ≠ 0 ∧ b*z ∈ cycl m ∧ (¬M.small (b*z) ∨ ¬M.small b) := by
  obtain ⟨n,hn,ha⟩ := clear_denominator F.odd hz
  exact normalize_aux F M n hn (cycl m).one_mem M.one (by simpa only [mul_one] using ha)

end Dyadic

end Directions.Biquad
