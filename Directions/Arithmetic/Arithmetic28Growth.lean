module

public import Directions.Arithmetic.Arithmetic28Fields

/-!
# A uniform degree obstruction for m ≤ 1.502 n

The field may vary with the configuration. In particular the implicit
threshold in the geometric input must not depend on the field.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions

open Corona

namespace Arithmetic

private theorem prime_rank (S : Finset ℕ) (hs : ∀ p∈S, Nat.Prime p) (p : ℕ)
    (hp : Nat.Prime p) (hx : ∀ q∈S, q<p) : 2*S.card + 1 ≤ p := by
  induction S using Finset.induction_on_max generalizing p with
  | empty => simpa using (show 1 ≤ p from hp.pos)
  | insert q S hq ih =>
    have hqp := hx q (mem_insert_self ..)
    have hq' := hs q (mem_insert_self ..)
    have hl := ih (fun x h => hs x (mem_insert_of_mem h)) q hq' hq
    rw [card_insert_of_notMem (fun he => lt_irrefl q (hq q he))]
    by_cases he : q = 2
    · omega
    have ho := Nat.odd_iff.mp (hq'.odd_of_ne_two he)
    have ho' := Nat.odd_iff.mp (hp.odd_of_ne_two (by have := hq'.two_le; omega))
    omega

private theorem rank_step {p k : ℕ} (hk : 0 < k) (hp : 2*k+1 ≤ p) :
    (16*k-4)*p^2 ≤ (16*(k+1)-4)*(p-1)^2 := by
  zify [show 4≤16*k by omega,show 4≤16*(k+1) by omega,show 1≤p by omega]
  nlinarith [mul_nonneg (show 0≤(p:ℤ)-2*k-1 by omega) (show 0≤16*(p:ℤ)-8 by omega)]

private theorem prime_product (S : Finset ℕ) (hs : ∀ p∈S, Nat.Prime p) (hn : S.Nonempty) :
    3*(∏ p∈S, p)^2 ≤ (16*S.card-4)*(∏ p∈S, (p-1))^2 := by
  induction S using Finset.induction_on_max with
  | empty => simp at hn
  | insert p S hq ih =>
    have hpn : p∉S := fun he => lt_irrefl p (hq p he)
    have hp := hs p (mem_insert_self ..)
    have hs' : ∀ q∈S, Nat.Prime q := fun x h => hs x (mem_insert_of_mem h)
    rw [card_insert_of_notMem hpn,prod_insert hpn,prod_insert hpn,mul_pow,mul_pow]
    rcases S.eq_empty_or_nonempty with he|he
    · subst S
      simp only [card_empty,prod_empty,one_pow,mul_one]
      have ht := Nat.pow_le_pow_left (show p ≤ 2*(p-1) by have := hp.two_le;omega) 2
      nlinarith
    calc
      _ = (3*(∏ q∈S, q)^2)*p^2 := by ring
      _ ≤ ((16*S.card-4)*(∏ q∈S, (q-1))^2)*p^2 :=
        Nat.mul_le_mul_right _ (ih hs' he)
      _ = ((16*S.card-4)*p^2)*(∏ q∈S, (q-1))^2 := by ring
      _ ≤ _ := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (rank_step (card_pos.mpr he) (prime_rank S hs' p hp hq))

/-- A version with only natural-number logarithms. -/
theorem totient_growth (r : ℕ) (hr : 1<r) :
    3*r^2 ≤ 16*Nat.log 2 r*r.totient^2 := by
  let S := r.primeFactors
  have hs : ∀ p∈S, Nat.Prime p := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hk : S.card ≤ Nat.log 2 r := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      2^S.card = ∏ _p∈S, 2 := by rw [prod_const]
      _ ≤ ∏ p∈S, p := prod_le_prod fun p h => (hs p h).two_le
      _ ≤ r := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
  let Q := ∏ p∈S, (p-1)
  have hQ : 0<Q := prod_pos fun p h => Nat.sub_pos_of_lt (hs p h).one_lt
  have hpf : r.totient*(∏ p∈S, p) = r*Q := Nat.totient_mul_prod_primeFactors r
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hQ 2)
  calc
    3*r^2*Q^2 = 3*(r*Q)^2 := by ring
    _ = r.totient^2*(3*(∏ p∈S, p)^2) := by rw [← hpf]; ring
    _ ≤ r.totient^2*((16*S.card-4)*Q^2) :=
      Nat.mul_le_mul_left _ (prime_product S hs (Nat.nonempty_primeFactors.mpr hr))
    _ ≤ r.totient^2*(16*Nat.log 2 r*Q^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

/-- The order can be chosen between the deficit and the direction count.
For a centred ellipse we take twice the odd period. -/
theorem Over.order_witness {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K] {P : Finset ℂ}
    (hp : Over K P) (hg : General P) (he : EllipseOrCentre P)
    (hm : (lines P).card+7 ≤ 2*P.card) :
    ∃ h : ℕ, 2*P.card ≤ (lines P).card+h ∧ h ≤ (lines P).card ∧
      h.totient ∣ 2*Module.finrank ℚ K := by
  rcases he.cases with hel|⟨p,hp',e⟩
  · obtain ⟨_,h,k,_,hd,_,_,hl,heq,_⟩ := hp.ellipse_data hel (by omega)
    have hk : 1≤k := Nat.pos_of_ne_zero (fun hk => by rw [hk,zero_mul] at hl;omega)
    have := Nat.mul_le_mul_right h hk
    exact ⟨h,by omega,by omega,hd⟩
  obtain ⟨q,h,hs,ht⟩ := centred_cyclic hg hp' e hm
  obtain ⟨_,hq,ho,hu⟩ := hs.parameters
  obtain ⟨hh,hx,F,_,hc,_⟩ := pattern_codes hs
  have hper : Periodic (codes (P.image F)) h := by rw [hc];exact hx.periodic
  have hd := hp.period F (directions_pos (by omega)) (by omega) hper
  have := Nat.mul_le_mul_right h hq
  rw [Nat.sub_mul,one_mul,mul_assoc] at ht
  exact ⟨2*h,by omega,by omega,by rw [Nat.totient_two_mul_of_odd ho];exact hd⟩

end Arithmetic

open Arithmetic

theorem jamison_field_order :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      500*(lines P).card ≤ 751*P.card →
      ∀ (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K], Over K P →
        ∃ h : ℕ, 1<h ∧ 2*P.card ≤ (lines P).card+h ∧ h ≤ (lines P).card ∧
          h.totient ∣ 2*Module.finrank ℚ K := by
  obtain ⟨N,h⟩ := jamison_principal_1502
  refine ⟨max N 2000,?_⟩
  intro P hg hn hm K _ hp
  have ht : (500:ℝ)*(lines P).card ≤ 751*P.card := by exact_mod_cast hm
  have hd := h P hg (by omega) (by linarith)
  obtain ⟨r,ha,hb,hc⟩ :=
    hp.order_witness hg (RimSpectrum.lifted hg (by omega) (by omega) hd) (by omega)
  exact ⟨r,by omega,ha,hb,hc⟩

theorem jamison_field_growth :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      500*(lines P).card ≤ 751*P.card →
      ∀ (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K], Over K P →
        3*(249*P.card)^2 ≤ 64*(500*Module.finrank ℚ K)^2 * Nat.log 2 (lines P).card := by
  obtain ⟨N,h⟩ := jamison_field_order
  refine ⟨N,?_⟩
  intro P hg hn hm K _ hp
  obtain ⟨r,hr,ha,hb,hc⟩ := h P hg hn hm K hp
  have ht := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega) hc
  calc
    _ ≤ 3*(500*r)^2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) _)
    _ = 500^2*(3*r^2) := by ring
    _ ≤ 500^2*(16*Nat.log 2 r*r.totient^2) := Nat.mul_le_mul_left _ (totient_growth r hr)
    _ ≤ 500^2*(16*Nat.log 2 (lines P).card*(2*Module.finrank ℚ K)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.log_mono_right hb))
        (Nat.pow_le_pow_left ht 2))
    _ = _ := by ring

end Directions
