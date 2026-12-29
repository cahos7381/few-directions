module

public import Directions.Arithmetic.Arithmetic28Growth
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# An elementary double-logarithmic degree bound

For S the distinct prime divisors of r, put k = floor(log₂ r) and
v(p) = floor(log₂ p). Counting the multiples of p from 1 to k gives
  ∑ v(p) / (p+1) ≤ floor(log₂ k) + 1.
Under the weights 1 / ∏_{p∈T} p this is the mean of ∑_{p∈T} v(p)
over all subsets T of S. At least half the mass therefore belongs to
products bounded by a fixed power of k. A harmonic sum over the
distinct products bounds r / φ(r) without analytic number theory.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical

namespace Directions.Arithmetic

private def bits (T : Finset ℕ) : ℕ := ∑ p∈T, Nat.log 2 p
private def mass (T : Finset ℕ) : ℚ := ∏ p∈T, (p:ℚ)⁻¹
private def total (S : Finset ℕ) : ℚ := ∏ p∈S, (1+(p:ℚ)⁻¹)

private theorem bits_prime {n : ℕ} (hn : 0<n) :
    bits n.primeFactors ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  unfold bits
  rw [← prod_pow_eq_pow_sum]
  exact (prod_le_prod (f := fun p => 2 ^ Nat.log 2 p) (g := fun p => p)
    (fun _ h => Nat.pow_log_le_self 2 (Nat.mem_primeFactors.mp h).1.ne_zero)).trans
    (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _))

private theorem count_multiples (k : ℕ) (S : Finset ℕ) (hs : ∀ p∈S, Nat.Prime p) :
    (∑ p∈S, (k/p)*Nat.log 2 p) ≤ k*Nat.log 2 k := by
  calc
    _ = ∑ p∈S, ∑ i∈range k, if p ∣ i+1 then Nat.log 2 p else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, Nat.card_multiples]
    _ = ∑ i∈range k, ∑ p∈S, if p ∣ i+1 then Nat.log 2 p else 0 := sum_comm
    _ ≤ ∑ _i∈range k, Nat.log 2 k := by
      apply sum_le_sum
      intro i hi
      rw [← sum_filter]
      have ht : S.filter (fun p => p∣i+1) ⊆ (i+1).primeFactors := by
        intro p hp
        obtain ⟨hp,hq⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hs p hp,hq,by omega⟩
      exact (sum_le_sum_of_subset ht).trans
        ((bits_prime (Nat.succ_pos i)).trans (Nat.log_mono_right (mem_range.mp hi)))
    _ = _ := by rw [sum_const,smul_eq_mul,card_range]

private theorem prime_mean {r k : ℕ} (hr : 1<r) (hk : k = Nat.log 2 r) :
    (∑ p∈r.primeFactors, (Nat.log 2 p:ℚ)/(p+1)) ≤ (Nat.log 2 k:ℚ)+1 := by
  have hk' : 0<k := hk.symm ▸ Nat.log_pos (by decide) hr
  have hs : ∀ p∈r.primeFactors, Nat.Prime p := fun _ h => (Nat.mem_primeFactors.mp h).1
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<k by exact_mod_cast hk')
  rw [mul_sum]
  calc
    _ ≤ ∑ p∈r.primeFactors, (((k/p:ℕ):ℚ)+1)*Nat.log 2 p := by
      apply sum_le_sum
      intro p hp
      have hl : (k:ℚ) ≤ (((k/p:ℕ):ℚ)+1)*(p+1) := by
        have hu := (Nat.lt_mul_div_succ k (hs p hp).pos).le
        have hu' : (k:ℚ)≤p*(((k/p:ℕ):ℚ)+1) := by exact_mod_cast hu
        nlinarith
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_right_comm]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by
      have hx := (Nat.add_le_add (count_multiples k _ hs)
        ((bits_prime (by omega : 0<r)).trans_eq hk.symm))
      unfold bits at hx
      simp only [add_mul,one_mul,sum_add_distrib,mul_add,mul_one]
      exact_mod_cast hx

private theorem total_eq (S : Finset ℕ) : total S = ∑ t∈S.powerset, mass t :=
  prod_one_add S

private theorem mass_nonneg (t : Finset ℕ) : 0≤mass t := by
  unfold mass
  exact prod_nonneg fun p _ => by positivity

private theorem mean_eq (S : Finset ℕ) (hs : ∀ p∈S, Nat.Prime p) :
    (∑ t∈S.powerset, mass t * bits t) = total S * ∑ p∈S, (Nat.log 2 p:ℚ)/(p+1) := by
  induction S using Finset.induction_on with
  | empty => simp [bits]
  | @insert p S hp ih =>
    have hp' : (0:ℚ)<p := by exact_mod_cast (hs p (mem_insert_self ..)).pos
    have ht : total (insert p S) = (1+(p:ℚ)⁻¹)*total S := prod_insert hp
    have haux : (∑ t∈S.powerset, mass (insert p t) * bits (insert p t)) =
        (p:ℚ)⁻¹ * ((Nat.log 2 p:ℚ)*total S + ∑ t∈S.powerset, mass t * bits t) := by
      rw [total_eq, mul_sum,← sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro t h
      have hn : p∉t := fun hpt => hp (mem_powerset.mp h hpt)
      unfold mass bits
      rw [prod_insert hn,sum_insert hn,Nat.cast_add]
      ring
    rw [sum_powerset_insert hp,haux,ih (fun x h => hs x (mem_insert_of_mem h)),ht,sum_insert hp]
    field_simp
    ring

private theorem dyadic (j : ℕ) :
    (∑ a∈Ioc (0:ℕ) (2^j), (a:ℚ)⁻¹) ≤ (j:ℚ)+1 := by
  induction j with
  | zero => norm_num [Nat.Ioc_succ_singleton]
  | succ j ih =>
    have hj := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ j)
    rw [← sum_Ioc_consecutive _ (Nat.zero_le _) hj]
    have hi : (∑ a∈Ioc ((2:ℕ)^j) (2^(j+1)), (a:ℚ)⁻¹) ≤ 1 := by
      calc
        _ ≤ ∑ _a∈Ioc ((2:ℕ)^j) (2^(j+1)), ((2^j:ℕ):ℚ)⁻¹ := by
          exact sum_le_sum fun a ha =>
            inv_anti₀ (by positivity) (by exact_mod_cast (mem_Ioc.mp ha).1.le)
        _ = 1 := by
          have hh : (2:ℕ)^(j+1)-2^j=2^j := by rw [pow_succ];omega
          rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,hh,mul_inv_cancel₀ (by positivity)]
    push_cast
    linarith

private theorem small_product (T : Finset ℕ) (hs : ∀ p∈T, Nat.Prime p) :
    (∏ p∈T, p) ≤ 2^(2*bits T) := by
  unfold bits
  rw [mul_sum,← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro p hp
  have hlog := Nat.log_pos (by decide : 1<2) (hs p hp).two_le
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) p).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem small_mass (S : Finset ℕ) (hs : ∀ p∈S, Nat.Prime p) (L : ℕ) :
    (∑ t∈S.powerset with bits t≤L, mass t) ≤ 2*(L:ℚ)+1 := by
  let F := S.powerset.filter (fun t => bits t≤L)
  let value (t : Finset ℕ) := ∏ p∈t, p
  have hv : ∀ t∈F, ∀ p∈t, Nat.Prime p := fun _ ht _ hp =>
    hs _ (mem_powerset.mp (mem_filter.mp ht).1 hp)
  have hinj : Set.InjOn value (F:Set (Finset ℕ)) := by
    intro a ha b hb he
    exact (Nat.primeFactors_prod (hv a ha)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hv b hb)))
  have hsub : F.image value ⊆ Ioc (0:ℕ) (2^(2*L)) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact mem_Ioc.mpr ⟨prod_pos (fun p h => (hv t ht p h).pos),
      (small_product t (hv t ht)).trans
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (mem_filter.mp ht).2))⟩
  calc
    _ = ∑ x∈F.image value, (x:ℚ)⁻¹ := by
      rw [sum_image hinj]
      exact sum_congr rfl fun t _ => by simp [mass,value,prod_inv_distrib]
    _ ≤ ∑ x∈Ioc (0:ℕ) (2^(2*L)), (x:ℚ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ _ := by simpa using dyadic (2*L)

private theorem total_bound (S : Finset ℕ) (hs : ∀ p∈S, Nat.Prime p) (L : ℕ)
    (hl : 0<L) (hm : (∑ p∈S, (Nat.log 2 p:ℚ)/(p+1)) ≤ L) :
    total S ≤ 2*(4*(L:ℚ)+1) := by
  have hl' : (0:ℚ)<L := by exact_mod_cast hl
  have htotal : 0≤total S := by
    rw [total_eq]
    exact sum_nonneg fun _ _ => mass_nonneg _
  have hsmall : (∑ t∈S.powerset with bits t≤2*L, mass t) ≤ 4*(L:ℚ)+1 := by
    have := small_mass S hs (2*L)
    push_cast at this
    linarith
  have hh : (2*(L:ℚ))*total S ≤
      (2*(L:ℚ))*(∑ t∈S.powerset with bits t≤2*L, mass t) +
        ∑ t∈S.powerset, mass t * bits t := by
    rw [total_eq,sum_filter, mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro t _
    have hn := mass_nonneg t
    split
    · exact le_add_of_nonneg_right (by positivity)
    next he =>
      have hx : 2*(L:ℚ) ≤ bits t := by exact_mod_cast (le_of_not_ge he)
      rw [mul_zero,zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_left hx hn
  rw [mean_eq S hs] at hh
  apply le_of_mul_le_mul_left _ hl'
  linarith [mul_le_mul_of_nonneg_left hm htotal,
    mul_le_mul_of_nonneg_left hsmall (show (0:ℚ)≤2*L by positivity)]

private theorem ratio_bound (S : Finset ℕ) (hs : ∀ p∈S, Nat.Prime p)
    (N : ℕ) (hn : 1≤N) (hq : ∀ p∈S, p≤N) :
    (∏ p∈S, ((p:ℚ)/(p-1))) ≤ (2*N/((N:ℚ)+1))*total S := by
  induction S using Finset.induction_on_max generalizing N with
  | empty =>
    simp only [prod_empty,total,mul_one]
    rw [le_div_iff₀ (by positivity)]
    have : (1:ℚ)≤N := by exact_mod_cast hn
    linarith
  | insert p S hx ih =>
    have hp := hs p (mem_insert_self ..)
    have hp' : (1:ℚ)<p := by exact_mod_cast hp.one_lt
    have hpn : (p:ℚ)≤N := by exact_mod_cast hq p (mem_insert_self ..)
    have hh : (1:ℕ)≤p-1 := by have := hp.two_le;omega
    have hprev := ih (fun q h => hs q (mem_insert_of_mem h)) (p-1) hh
      (fun q h => Nat.le_sub_one_of_lt (hx q h))
    have hnot : p∉S := fun h => lt_irrefl p (hx p h)
    have ht : total (insert p S) = (1+(p:ℚ)⁻¹)*total S := prod_insert hnot
    have hmono : (2:ℚ)*p/((p:ℚ)+1) ≤ 2*N/((N:ℚ)+1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [prod_insert hnot]
    calc
      _ ≤ ((p:ℚ)/(p-1))*(2*((p-1:ℕ):ℚ)/(((p-1:ℕ):ℚ)+1)*total S) :=
        mul_le_mul_of_nonneg_left hprev (div_nonneg (by positivity) (by linarith))
      _ = (2:ℚ)*p/((p:ℚ)+1)*total (insert p S) := by
        rw [ht,Nat.cast_sub hp.one_lt.le,Nat.cast_one,sub_add_cancel]
        have hpp : (0:ℚ)<p := by positivity
        have hpm : (0:ℚ)<p-1 := by linarith
        field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right hmono
        rw [total_eq]
        exact sum_nonneg fun _ _ => mass_nonneg _

private theorem totient_ratio (r : ℕ) :
    (r.totient:ℚ)*(∏ p∈r.primeFactors, ((p:ℚ)/(p-1))) = r := by
  have hp : ∀ p∈r.primeFactors, Nat.Prime p := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hn : 0 < ∏ p∈r.primeFactors, (p-1) :=
    prod_pos fun p h => Nat.sub_pos_of_lt (hp p h).one_lt
  have he : (∏ p∈r.primeFactors, ((p:ℚ)-1)) = ((∏ p∈r.primeFactors, (p-1):ℕ):ℚ) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p h => by rw [Nat.cast_sub (hp p h).one_lt.le,Nat.cast_one]
  rw [prod_div_distrib,he,← mul_div_assoc,div_eq_iff (by positivity),←Nat.cast_prod]
  exact_mod_cast Nat.totient_mul_prod_primeFactors r

/-- A fully elementary integer bound. The constant is deliberately loose. -/
theorem totient_loglog (r : ℕ) (hr : 1<r) :
    r ≤ (16*Nat.log 2 (Nat.log 2 r)+20)*r.totient := by
  let S := r.primeFactors
  let a := Nat.log 2 (Nat.log 2 r)
  have hs : ∀ p∈S, Nat.Prime p := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hp := ratio_bound S hs r hr.le fun _ h =>
    Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp h).2.1
  have hu := total_bound S hs (a+1) (by omega)
    (by push_cast; exact prime_mean hr rfl)
  have hnonneg : 0≤total S := by
    rw [total_eq]
    exact sum_nonneg fun _ _ => mass_nonneg _
  have htwo : 2*(r:ℚ)/(r+1) ≤ 2 := by rw [div_le_iff₀ (by positivity)];linarith
  have hcap : (∏ p∈S, ((p:ℚ)/(p-1))) ≤ 16*(a:ℚ)+20 := by
    push_cast at hu
    linarith [mul_le_mul_of_nonneg_right htwo hnonneg]
  have ht := mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α:=ℚ) r.totient)
  unfold S at ht
  rw [totient_ratio,mul_comm] at ht
  exact_mod_cast ht

end Directions.Arithmetic

namespace Directions

open Arithmetic

/-- The threshold is absolute. Even a varying field needs degree
Ω(n / log log n) to support a configuration with m ≤ 1.502 n. -/
theorem jamison_field_loglog :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      500*(lines P).card ≤ 751*P.card →
      ∀ (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K], Over K P →
        249*P.card ≤ 1000*(16*Nat.log 2 (Nat.log 2 (lines P).card)+20)*Module.finrank ℚ K := by
  obtain ⟨N,h⟩ := jamison_field_order
  refine ⟨N,?_⟩
  intro P hg hn hm K _ hp
  obtain ⟨r,hr,ha,hb,hc⟩ := h P hg hn hm K hp
  have ht := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega) hc
  have hl := Nat.log_mono_right (b:=2) (Nat.log_mono_right (b:=2) hb)
  calc
    _ ≤ 500*r := by omega
    _ ≤ 500*((16*Nat.log 2 (Nat.log 2 r)+20)*r.totient) :=
      Nat.mul_le_mul_left _ (totient_loglog r hr)
    _ ≤ 500*((16*Nat.log 2 (Nat.log 2 (lines P).card)+20)*(2*Module.finrank ℚ K)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) ht)
    _ = _ := by ring

end Directions
