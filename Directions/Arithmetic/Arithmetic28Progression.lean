module

public import Directions.Arithmetic.Arithmetic28Limits

/-!
# Extremal totient ratios along a progression

Within t ≡ b mod Q, the primes dividing Q but not b cannot divide t.
All other primes can be imposed by a single Chinese remainder step.
The density constant therefore depends on the product of the excluded
primes, even when Q is not squarefree.
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology Classical

namespace Directions.Arithmetic

variable {Q b t f h n : ℕ} {c a : ℝ}

theorem phiRatio_pos (hn : 0<n) : 0<phiRatio n :=
  div_pos (by exact_mod_cast Nat.totient_pos.mpr hn) (by positivity)

theorem phiRatio_coprime (hc : h.Coprime t) :
    phiRatio (h*t) = phiRatio h * phiRatio t := by
  simp only [phiRatio,Nat.totient_mul hc,Nat.cast_mul]
  rw [mul_div_mul_comm]

theorem phiRatio_support (hf : 0<f) (hh : 0<h) (hs : f.primeFactors ⊆ h.primeFactors) :
    phiRatio h ≤ phiRatio f := by
  have hp (n : ℕ) (hn : 0<n) :
      phiRatio n = ∏ p∈n.primeFactors, (1-(p:ℝ)⁻¹) := by
    have he := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at he
    rw [phiRatio,he,mul_div_cancel_left₀ _ (by positivity)]
  rw [hp h hh,hp f hf]
  apply prod_le_prod_of_subset_of_le_one₀ hs
  · intro p hp
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le))
  exact fun _ _ _ => sub_le_self _ (by positivity)

/-- The squarefree product of the primes excluded by a progression. -/
def excluded (Q b : ℕ) : ℕ := ∏ p∈Q.primeFactors with ¬p∣b, p

theorem excluded_pos (Q b : ℕ) : 0<excluded Q b :=
  prod_pos fun _ h => (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos

theorem excluded_coprime (ht : t ≡ b [MOD Q]) : (excluded Q b).Coprime t := by
  apply Nat.Coprime.prod_left
  intro p hp
  obtain ⟨hq,hb⟩ := mem_filter.mp hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hq
  exact hpr.coprime_iff_not_dvd.mpr (fun h => hb ((ht.dvd_iff hd).mp h))

/-- All primes of f reappear after adding the excluded factors. -/
theorem progression_witness (hQ : 0<Q) (b : ℕ) (hf : 0<f) :
    ∃ t, 0<t ∧ t≡b [MOD Q] ∧ t≤2*Q*f ∧
      phiRatio (excluded Q b)*phiRatio t ≤ phiRatio f := by
  let S := f.primeFactors.filter (fun p => ¬p∣Q)
  let L := ∏ p∈S, p
  have hp : 0<L := prod_pos fun _ h =>
    (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos
  have hl : L≤f := by
    apply le_trans _ (Nat.le_of_dvd hf (Nat.prod_primeFactors_dvd f))
    exact prod_le_prod_of_subset_of_one_le (filter_subset ..)
      fun _ h _ => (Nat.mem_primeFactors.mp h).1.one_lt.le
  have hc : L.Coprime Q := Nat.Coprime.prod_left fun p h =>
    (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.coprime_iff_not_dvd.mpr
      (mem_filter.mp h).2
  let u := Nat.chineseRemainder hc 0 b
  have hu : (u:ℕ)<L*Q := Nat.chineseRemainder_lt_mul hc 0 b hp.ne' hQ.ne'
  let t := (u:ℕ)+L*Q
  have ht : t≡b [MOD Q] := (Nat.add_mul_mod_self_right ..).trans u.2.2
  have hd : L∣t := dvd_add (Nat.modEq_zero_iff_dvd.mp u.2.1) (Nat.dvd_mul_right ..)
  have ht0 : 0<t := by unfold t;positivity
  refine ⟨t,ht0,ht,by unfold t;nlinarith [Nat.mul_le_mul_right Q hl],?_⟩
  rw [←phiRatio_coprime (excluded_coprime ht)]
  apply phiRatio_support hf (Nat.mul_pos (excluded_pos Q b) ht0)
  intro p hpf
  have hpr := (Nat.mem_primeFactors.mp hpf).1
  refine Nat.mem_primeFactors.mpr ⟨hpr,?_,(Nat.mul_pos (excluded_pos Q b) ht0).ne'⟩
  by_cases hq : p∣Q
  · by_cases hb : p∣b
    · exact dvd_mul_of_dvd_right ((ht.dvd_iff hq).mpr hb) _
    have hpe : p∣excluded Q b := dvd_prod_of_mem (fun p : ℕ => p)
      (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hq,hQ.ne'⟩,hb⟩)
    exact dvd_mul_of_dvd_left hpe _
  have hpl : p∣L := dvd_prod_of_mem (fun p : ℕ => p) (mem_filter.mpr ⟨hpf,hq⟩)
  exact dvd_mul_of_dvd_right (hpl.trans hd) _

/-- A family of arbitrarily large members retaining only fixed prime factors. -/
theorem progression_high (hQ : 0<Q) (b N : ℕ) :
    ∃ t, N≤t ∧ t≡b [MOD Q] ∧
      phiRatio ((b+Q)*(Q+1)) ≤ phiRatio t := by
  let t := (b+Q)*(Q+1)^N
  have hq : 0<b+Q := by omega
  have ht : 0<t := by unfold t;positivity
  have hl : N≤t := by
    apply Nat.lt_two_pow_self.le.trans
    exact (Nat.pow_le_pow_left (by omega : 2≤Q+1) N).trans (Nat.le_mul_of_pos_left _ hq)
  have h1 : Q+1≡1 [MOD Q] := by change (Q+1)%Q=1%Q;rw [add_comm,Nat.add_mod_right]
  have h2 : (Q+1)^N≡1 [MOD Q] := by simpa using h1.pow N
  have h3 : b+Q≡b [MOD Q] := Nat.add_mod_right ..
  refine ⟨t,hl,by simpa [t] using h3.mul h2,?_⟩
  have hpos : 0<(b+Q)*(Q+1) := by positivity
  apply phiRatio_support ht hpos
  intro p hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨hpr,hpr.dvd_mul.mpr ?_,hpos.ne'⟩
  exact (hpr.dvd_mul.mp hd).imp id hpr.dvd_of_dvd_pow

theorem MertensInput.lower_range (hm : MertensInput c) (ha : 0<a) (hac : a<c)
    (hQ : 0<Q) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 0<h → h≤Q*n → a ≤ loglog n * phiRatio h := by
  obtain ⟨d,had,hdc⟩ := exists_between hac
  have ht : Tendsto (fun n : ℕ => Q*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => Nat.le_mul_of_pos_left _ hQ) tendsto_id
  filter_upwards [ht.eventually (hm.lower (ha.trans had).le hdc),
    eventually_ge_atTop Q,eventually_ge_atTop 2,
    loglog_atTop.eventually (eventually_ge_atTop (a*Real.log 2/(d-a))),
    loglog_atTop.eventually (eventually_gt_atTop 0)] with n hn hQn hn2 he hL
  intro h hh hh'
  have hr := hn h hh (by omega)
  have hu : loglog (Q*n) ≤ loglog n + Real.log 2 := by
    have hp : 0<Real.log n := Real.log_pos (by exact_mod_cast hn2)
    apply (loglog_mono (by nlinarith : 2≤Q*n) (by nlinarith : Q*n≤n^2)).trans
    unfold loglog
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne']
    linarith
  rw [div_le_iff₀ (by linarith)] at he
  apply le_of_mul_le_mul_left _ (show 0<loglog (Q*n) from
    hL.trans_le (loglog_mono hn2 (Nat.le_mul_of_pos_left _ hQ)))
  linarith [mul_le_mul_of_nonneg_left hu ha.le,mul_le_mul_of_nonneg_left hr hL.le]

theorem MertensInput.progression_low (hm : MertensInput c) (hc : 0<c) (ha : c<a)
    (hQ : 0<Q) (b : ℕ) :
    ∃ᶠ t : ℕ in atTop, t≡b [MOD Q] ∧
      loglog (2*t)*(phiRatio (excluded Q b)*phiRatio t) ≤ a := by
  let R := excluded Q b
  have hR := excluded_pos Q b
  have ha0 := hc.trans ha
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,⟨f,hf,hf',hu⟩,hl,hL⟩ := ( (hm.seed hc ha
      (by positivity : (0:ℝ)<1/(4*Q))).and
    ((loglog_atTop.eventually (eventually_gt_atTop (a*R*N))).and
     (loglog_atTop.eventually (eventually_ge_atTop 0)))).exists
  obtain ⟨t,ht,htb,ht',htr⟩ := progression_witness hQ b hf
  have hlt : 2*t≤n := by
    have hh : (t:ℝ)≤2*Q*f := by exact_mod_cast ht'
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hf'
    exact_mod_cast (show (2:ℝ)*t≤n by linarith)
  have hsmall := (mul_le_mul_of_nonneg_left htr hL).trans hu
  refine ⟨t,?_,htb,?_⟩
  · rw [←phiRatio_coprime (excluded_coprime htb)] at hsmall
    have hp : 0<R*t := Nat.mul_pos hR ht
    have hs : (1:ℝ)≤(R*t).totient := by exact_mod_cast Nat.totient_pos.mpr hp
    have he := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) (R*t))
    rw [mul_assoc,phiRatio_mul hp,Nat.cast_mul] at he
    by_contra! hh
    have htn : (t:ℝ)≤N := by exact_mod_cast hh.le
    linarith [mul_le_mul_of_nonneg_left hs hL,
      mul_le_mul_of_nonneg_left htn (show (0:ℝ)≤a*R by positivity)]
  exact (mul_le_mul_of_nonneg_right (loglog_mono (by omega) hlt)
    (mul_nonneg (phiRatio_nonneg _) (phiRatio_nonneg _))).trans hsmall

end Directions.Arithmetic
