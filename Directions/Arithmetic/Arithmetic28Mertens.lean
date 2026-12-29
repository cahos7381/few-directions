module

public import Directions.Arithmetic.Arithmetic28Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Reduction to a single analytic number-theory input

MertensInput c is the classical prime product theorem written for the
factorial. It is a hypothesis throughout these asymptotic statements.
The upper and lower bounds for all endpoints in the relevant intervals
are derived from it, with no other asymptotic arithmetic hypotheses.
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology Classical

namespace Directions.Arithmetic

def phiRatio (h : ℕ) : ℝ := (h.totient:ℝ)/h

def loglog (n : ℕ) : ℝ := Real.log (Real.log n)

/-- At the classical constant c = exp (−γ) this is Mertens' product theorem. -/
def MertensInput (c : ℝ) : Prop :=
  Tendsto (fun k : ℕ => Real.log k * phiRatio k.factorial) atTop (𝓝 c)

theorem loglog_atTop : Tendsto loglog atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem phiRatio_nonneg (h : ℕ) : 0≤phiRatio h := by unfold phiRatio;positivity

theorem phiRatio_mul {h : ℕ} (hh : 0<h) : phiRatio h * h = h.totient := by
  rw [phiRatio, div_mul_cancel₀ _ (by positivity)]

theorem phiRatio_dvd {f h : ℕ} (hf : 0<f) (hh : 0<h) (hd : f∣h) :
    phiRatio h ≤ phiRatio f := by
  rw [phiRatio,phiRatio,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast totient_ratio_mono hd hh

private theorem phiRatio_product {h : ℕ} (hh : 0<h) :
    phiRatio h = ∏ p∈h.primeFactors, (1-(p:ℝ)⁻¹) := by
  have he := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors h)
  push_cast at he
  rw [phiRatio,he,mul_div_cancel_left₀ _ (by positivity)]

private theorem product_tail (T : Finset ℕ) (k : ℕ)
    (ht : ∀ p∈T, k<p) :
    (k:ℝ)-T.card ≤ k*∏ p∈T, (1-(p:ℝ)⁻¹) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpk : (k:ℝ)<p := by exact_mod_cast ht p (mem_insert_self ..)
    have hp' : (0:ℝ)<p := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hinv : (0:ℝ)≤1-(p:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.zero_le k).trans_lt (ht p (mem_insert_self ..))))
    have hh := ih fun q hq => ht q (mem_insert_of_mem hq)
    rw [card_insert_of_notMem hp,prod_insert hp,mul_left_comm]
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_left hh hinv)
    have hq : ((k:ℝ)-S.card)/p ≤ 1 := by
      rw [div_le_iff₀ hp']
      linarith [Nat.cast_nonneg (α:=ℝ) S.card]
    rw [div_eq_mul_inv] at hq
    linarith

private theorem prime_count {h : ℕ} (hh : 0<h) :
    h.primeFactors.card ≤ Nat.log 2 h := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    _ = ∏ _p∈h.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p∈h.primeFactors, p :=
      prod_le_prod fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ h := Nat.le_of_dvd hh (Nat.prod_primeFactors_dvd _)

private theorem large_primes {n h B k : ℕ} (hn : 0<n) (hh : 0<h) (hl : h≤2*n)
    (hk : k=(B+1)*Nat.log 2 (2*n)) :
    (B:ℝ)*phiRatio k.factorial ≤ (B+1)*phiRatio h := by
  let S := h.primeFactors
  let F := k.factorial.primeFactors
  let T := S\F
  let v (p : ℕ) := 1-(p:ℝ)⁻¹
  have hsize : T.card ≤ Nat.log 2 (2*n) :=
    (card_le_card sdiff_subset).trans ((prime_count hh).trans (Nat.log_mono_right hl))
  have ht : ∀ p∈T, k<p := by
    intro p hp
    obtain ⟨hs,hf⟩ := mem_sdiff.mp hp
    have hpr := (Nat.mem_primeFactors.mp hs).1
    exact lt_of_not_ge fun hp' => hf (Nat.mem_primeFactors.mpr
      ⟨hpr,Nat.dvd_factorial hpr.pos hp',(Nat.factorial_pos _).ne'⟩)
  have htail : (B:ℝ) ≤ (B+1)*∏ p∈T, v p := by
    have hp : (0:ℝ)<Nat.log 2 (2*n) := by
      exact_mod_cast Nat.log_pos (by decide : 1<2) (by omega : 2≤2*n)
    have hz : ((T.card:ℝ)) ≤ Nat.log 2 (2*n) := by exact_mod_cast hsize
    have hq := product_tail T k ht
    rw [hk] at hq
    push_cast at hq
    apply le_of_mul_le_mul_right _ hp
    unfold v
    linarith
  have hv : (∏ p∈T, v p)*phiRatio k.factorial ≤ phiRatio h := by
    rw [phiRatio_product (Nat.factorial_pos k),phiRatio_product hh]
    change (∏ p∈S\F, v p)*(∏ p∈F, v p) ≤ ∏ p∈S, v p
    have he : S\F=(S∪F)\F := by ext; simp
    rw [he,prod_sdiff subset_union_right]
    apply prod_le_prod_of_subset_of_le_one₀ subset_union_left
    · intro p hp
      have hp' : Nat.Prime p := (mem_union.mp hp).elim
        (fun h => (Nat.mem_primeFactors.mp h).1) (fun h => (Nat.mem_primeFactors.mp h).1)
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp'.one_lt.le))
    exact fun p _ _ => sub_le_self _ (by positivity)
  apply (mul_le_mul_of_nonneg_right htail (phiRatio_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

private theorem cutoff_size (B : ℕ) :
    Tendsto (fun n : ℕ => (B+1)*Nat.log 2 (2*n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop (2^a:ℕ)] with n hn
  have hh := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^a≤2*n by omega)
  exact hh.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos B))

private theorem cutoff_log (B : ℕ) {n : ℕ} (hn : 2≤n) :
    Real.log (((B+1)*Nat.log 2 (2*n):ℕ):ℝ) ≤
      loglog n + Real.log (2*((B:ℝ)+1)/Real.log 2) := by
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have hp : (0:ℝ)<Real.log n := Real.log_pos hn'
  have h2 : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have hs : 0 < Nat.log 2 (2*n) := Nat.log_pos (by decide) (by omega)
  have ha : (2:ℝ)^(Nat.log 2 (2*n))≤(n:ℝ)^2 := by
    exact_mod_cast (Nat.pow_log_le_self 2 (show 2*n≠0 by omega)).trans (show 2*n≤n^2 by nlinarith)
  have hlog := Real.log_le_log (by positivity) ha
  rw [Real.log_pow,Real.log_pow] at hlog
  push_cast at hlog
  unfold loglog
  rw [←Real.log_mul hp.ne' (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [←mul_div_assoc,le_div_iff₀ h2]
  linarith [mul_le_mul_of_nonneg_left hlog (show (0:ℝ)≤B+1 by positivity)]

/-- The Mertens product yields a bound uniform for all orders h up to 2n.
Primes above (B+1) floor(log₂(2n)) lose at most 1/(B+1) of the product. -/
theorem MertensInput.lower {c a : ℝ} (hm : MertensInput c) (ha : 0≤a) (hac : a<c) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 0<h → h≤2*n → a ≤ loglog n * phiRatio h := by
  obtain ⟨b,hab,hbc⟩ := exists_between hac
  obtain ⟨B,hB⟩ := exists_nat_gt (a/(b-a))
  rw [div_lt_iff₀ (by linarith)] at hB
  let C := Real.log (2*((B:ℝ)+1)/Real.log 2)
  let K (n : ℕ) := (B+1)*Nat.log 2 (2*n)
  have hδ : (0:ℝ)<B*b-a*(B+1) := by linarith
  have hk : Tendsto K atTop atTop := cutoff_size B
  have hM : ∀ᶠ k : ℕ in atTop, b≤Real.log k*phiRatio k.factorial :=
    (show Tendsto _ _ _ from hm).eventually_const_le hbc
  filter_upwards [eventually_ge_atTop 2,hk.eventually (eventually_ge_atTop 2),
    hk.eventually hM,loglog_atTop.eventually (eventually_ge_atTop 0),
    loglog_atTop.eventually (eventually_ge_atTop (a*(B+1)*C/(B*b-a*(B+1))))] with n hn hn' hb hL hC
  intro h hh hu
  have hp : 0<Real.log (K n) := Real.log_pos (by exact_mod_cast hn')
  have hlog : Real.log (K n) ≤ loglog n + C := cutoff_log B hn
  rw [div_le_iff₀ hδ] at hC
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(B+1)*Real.log (K n) by positivity)
  calc
    _ ≤ loglog n * (B*b) := by
      linarith [mul_le_mul_of_nonneg_left hlog (show (0:ℝ)≤a*(B+1) by positivity)]
    _ ≤ loglog n * (B*(Real.log (K n)*phiRatio (K n).factorial)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) hL
    _ = loglog n * Real.log (K n) * (B*phiRatio (K n).factorial) := by ring
    _ ≤ loglog n * Real.log (K n) * ((B+1)*phiRatio h) := by
      exact mul_le_mul_of_nonneg_left (large_primes (by omega) hh hu rfl) (by positivity)
    _ = _ := by ring

private theorem factorial_band {k₀ n : ℕ} (hu : k₀.factorial^2≤n) :
    ∃ k : ℕ, k₀≤k ∧ k.factorial^2≤n ∧ n<(k+1).factorial^2 := by
  have he : ∃ k : ℕ, n<(k+1).factorial^2 :=
    ⟨n,by nlinarith [Nat.self_le_factorial (n+1)]⟩
  let k := Nat.find he
  have ht : n<(k+1).factorial^2 := Nat.find_spec he
  refine ⟨k,?_,?_,ht⟩
  · by_contra! hk
    have := Nat.pow_le_pow_left (Nat.factorial_le (show k+1≤k₀ by omega)) 2
    omega
  by_cases hk : k=0
  · have : (0:ℕ).factorial^2≤k₀.factorial^2 :=
      Nat.pow_le_pow_left (Nat.factorial_le (Nat.zero_le _)) _
    rw [hk]
    exact this.trans hu
  have hmin := Nat.find_min he (show k-1<k by omega)
  rw [Nat.sub_add_cancel (by omega)] at hmin
  exact le_of_not_gt hmin

private theorem factorial_log {n k : ℕ} (hk : 2≤k) (hn : 2≤n)
    (ht : n<(k+1).factorial^2) :
    loglog n ≤ Real.log k + loglog k + Real.log 8 := by
  have hk' : (2:ℝ)≤k := by exact_mod_cast hk
  have hp : 0<Real.log k := Real.log_pos (by linarith)
  have hs : (n:ℝ) ≤ (((k:ℝ)+1)^(k+1))^2 := by
    exact_mod_cast ht.le.trans (Nat.pow_le_pow_left (Nat.factorial_le_pow _) 2)
  have h1 := Real.log_le_log (by positivity) hs
  rw [Real.log_pow,Real.log_pow] at h1
  push_cast at h1
  have h2 := Real.log_le_log (by positivity) (show (k:ℝ)+1≤k^2 by nlinarith)
  rw [Real.log_pow] at h2
  push_cast at h2
  have h3 : Real.log n ≤ (k*Real.log k)*8 := by
    linarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ)≤k+1 by positivity),
      mul_le_mul_of_nonneg_right (show (k:ℝ)+1≤2*k by linarith) hp.le]
  unfold loglog
  rw [←Real.log_mul (by positivity) hp.ne',←Real.log_mul (by positivity) (by norm_num)]
  exact Real.log_le_log (Real.log_pos (by exact_mod_cast hn)) h3

private theorem log_padding {a b : ℝ} (hb : 0<b) (hba : b<a) :
    ∀ᶠ k : ℕ in atTop,
      b*(Real.log k + loglog k + Real.log 8) ≤ a*Real.log k := by
  have ht : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hδ : 0<(a-b)/(2*b) := by exact div_pos (by linarith) (by positivity)
  filter_upwards [ht.eventually (Real.isLittleO_log_id_atTop.bound hδ),
    ht.eventually (eventually_ge_atTop (2*b*Real.log 8/(a-b))),
    ht.eventually (eventually_ge_atTop 0)] with k h h' h0
  have hl : loglog k ≤ (a-b)/(2*b)*Real.log k := by
    rw [id,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h0] at h
    exact (le_abs_self _).trans h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hl
  rw [div_le_iff₀ (by linarith)] at h'
  linarith

/-- An asymptotically optimal factorial can be made smaller than any
fixed positive fraction of n. -/
theorem MertensInput.seed {c a δ : ℝ} (hm : MertensInput c) (hc : 0<c) (hca : c<a)
    (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∃ f : ℕ, 0<f ∧ (f:ℝ)≤δ*n ∧ loglog n * phiRatio f ≤ a := by
  obtain ⟨b,hcb,hba⟩ := exists_between hca
  have hb := hc.trans hcb
  have hM : ∀ᶠ k : ℕ in atTop, Real.log k*phiRatio k.factorial≤b :=
    (show Tendsto _ _ _ from hm).eventually_le_const hcb
  have hF : ∀ᶠ k : ℕ in atTop, 1/δ≤(k:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2:ℕ)).and (hM.and (hF.and (log_padding hb hba))))
  filter_upwards [eventually_ge_atTop (N.factorial^2),eventually_ge_atTop 2] with n hn hn'
  obtain ⟨k,hk,hf,ht⟩ := factorial_band hn
  obtain ⟨hk',hb',hδ',hp⟩ := hN k hk
  have hpos := Nat.factorial_pos k
  refine ⟨k.factorial,hpos,?_,?_⟩
  · have hq : 1/δ≤(k.factorial:ℝ) := hδ'.trans (by exact_mod_cast Nat.self_le_factorial k)
    rw [div_le_iff₀ hδ] at hq
    have hsq : (k.factorial:ℝ)^2≤n := by exact_mod_cast hf
    nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) k.factorial),
      mul_le_mul_of_nonneg_left hsq hδ.le]
  have hpad : b*loglog n ≤ a*Real.log k :=
    (mul_le_mul_of_nonneg_left (factorial_log hk' hn' ht) hb.le).trans hp
  apply le_of_mul_le_mul_left _ hb
  linarith [mul_le_mul_of_nonneg_right hpad (phiRatio_nonneg k.factorial),
    mul_le_mul_of_nonneg_left hb' (hc.trans hca).le]

/-- A short interval starting at x n contains an order whose totient
ratio is close to the optimal one, for every sufficiently large n. -/
theorem MertensInput.near {c a x δ : ℝ} (hm : MertensInput c) (hc : 0<c) (hca : c<a)
    (hx : 0<x) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, x*n≤t ∧ (t:ℝ)≤(x+δ)*n ∧ loglog n * phiRatio t ≤ a := by
  filter_upwards [hm.seed hc hca hδ,eventually_ge_atTop 1,
    loglog_atTop.eventually (eventually_ge_atTop 0)] with n he hn hL
  obtain ⟨f,hf,hb,hu⟩ := he
  obtain ⟨t,hd,ht,ht'⟩ := nearby_multiple ⌈x*n⌉₊ hf
  have ht0 : x*n≤(t:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ht)
  have ht1 : (0:ℝ)<t := lt_of_lt_of_le (by positivity) ht0
  refine ⟨t,ht0,?_,(mul_le_mul_of_nonneg_left
    (phiRatio_dvd hf (by exact_mod_cast ht1) hd) hL).trans hu⟩
  have ht2 : (t:ℝ)+1≤⌈x*n⌉₊+(f:ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht'
  linarith [Nat.ceil_lt_add_one (show 0≤x*n by positivity)]

end Directions.Arithmetic
