module

public import Lift30.Background.Orders.CotPowers

/-!
# Short simultaneous lifts of four roots of unity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Cot

variable {N : ℕ} {g a b c d : ℂ}

def box (N i j : ℕ) (hN : 0 < N) : Fin 4 :=
  ⟨4*(i*j%N)/N, (Nat.div_lt_iff_lt_mul hN).mpr (by have := Nat.mod_lt (i*j) hN;omega)⟩

theorem close {i j k : ℕ} (hN : 0 < N) (he : box N i j hN = box N i k hN) :
    4 * |(↑(i*j%N) : ℤ) - ↑(i*k%N)| < (N : ℤ) := by
  have hh := congrArg Fin.val he
  change 4*(i*j%N)/N = 4*(i*k%N)/N at hh
  have hm (r : ℕ) : 4*(i*r%N)/N*N ≤ 4*(i*r%N) ∧
      4*(i*r%N) < (4*(i*r%N)/N+1)*N :=
    ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul hN).mp (by omega)⟩
  have hj := hm j
  have hk := hm k
  rw [hh,add_mul,one_mul] at hj
  rw [add_mul,one_mul] at hk
  rcases le_total (i*j%N) (i*k%N) with h|h
  · rw [abs_of_nonpos (by omega)];omega
  rw [abs_of_nonneg (by omega)];omega

theorem power_diff {i j k : ℕ} (hN : 0 < N) (hg : IsPrimitiveRoot g N)
    (hj : k < j) : g^((↑(i*j%N) : ℤ) - ↑(i*k%N)) = (g^i)^(j-k) := by
  rw [zpow_sub₀ (hg.ne_zero hN.ne'),zpow_natCast,zpow_natCast,hg.eq_orderOf,
    pow_mod_orderOf,pow_mod_orderOf,←pow_mul,div_eq_iff (pow_ne_zero _ (hg.ne_zero hN.ne')),
    ←pow_add,←mul_add,Nat.sub_add_cancel hj.le]

def Short (N : ℕ) (g a : ℂ) (q : ℕ) : Prop :=
  ∃ i : ℤ, 4 * |i| < (N : ℤ) ∧ g ^ i = (a^210)^q

theorem four_lifts (hN : 0 < N) (hg : IsPrimitiveRoot g N)
    (ha : a^N = 1) (hb : b^N = 1) (hc : c^N = 1) (hd : d^N = 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 256 ∧ Short N g a q ∧ Short N g b q ∧
      Short N g c q ∧ Short N g d q := by
  let : NeZero N := ⟨hN.ne'⟩
  have hp {x : ℂ} (hx : x^N = 1) : (x^210)^N = 1 := by
    rw [←pow_mul,mul_comm,pow_mul,hx,one_pow]
  obtain ⟨u,_,hu⟩ := hg.eq_pow_of_pow_eq_one (hp ha)
  obtain ⟨v,_,hv⟩ := hg.eq_pow_of_pow_eq_one (hp hb)
  obtain ⟨w,_,hw⟩ := hg.eq_pow_of_pow_eq_one (hp hc)
  obtain ⟨x,_,hx⟩ := hg.eq_pow_of_pow_eq_one (hp hd)
  let B (j : Fin 257) := (box N u j hN,box N v j hN,box N w j hN,box N x j hN)
  obtain ⟨j,k,hjk,he⟩ : ∃ j k : Fin 257, k < j ∧ B j = B k := by
    obtain ⟨j,k,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt B (by simp)
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨k,j,h,he.symm⟩
    exact ⟨j,k,h,he⟩
  have hs {i : ℕ} {z : ℂ} (hz : g^i = z^210) (h : box N i j hN = box N i k hN) :
      Short N g z (j.val-k.val) :=
    ⟨_,close hN h,by rw [power_diff hN hg hjk,hz]⟩
  simp only [B,Prod.mk.injEq] at he
  exact ⟨j.val-k.val,by omega,by omega,hs hu he.1,hs hv he.2.1,hs hw he.2.2.1,hs hx he.2.2.2⟩


open Classical in
def index (N : ℕ) (g : ℂ) (L : ℤ) (z : ℂ) : ℤ :=
  if h : ∃ i : ℤ, L ≤ i ∧ i < L+N ∧ g^i = z then h.choose else 0

theorem index_eq (hN : 0 < N) (hg : IsPrimitiveRoot g N) {L i : ℤ}
    (h : L ≤ i ∧ i < L+N) : index N g L (g^i) = i := by
  have e : ∃ j : ℤ, L ≤ j ∧ j < L+N ∧ g^j = g^i := ⟨i,h.1,h.2,rfl⟩
  rw [index,dite_eq_left e]
  obtain ⟨h₁,h₂,h₃⟩ := e.choose_spec
  have hd : (N : ℤ) ∣ e.choose-i := by
    rw [←hg.zpow_eq_one_iff_dvd,zpow_sub₀ (hg.ne_zero hN.ne'),h₃,
      div_self (zpow_ne_zero _ (hg.ne_zero hN.ne'))]
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

theorem width (x : ℤ) : max 0 x - min 0 x = |x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h];omega
  rw [abs_of_nonpos h];omega

variable {h : ℕ} {A B C D : Letter h}

/-- All ten exponents in the expansion are in a common interval of length
less than the period. Reduction modulo the period loses no information. -/
theorem lifts_vanish (hN : 0 < 2*h) (hg : IsPrimitiveRoot g (2*h))
    (r : rel A.val B.val C.val D.val = 0)
    (s : 4*|A.wt| < ((2*h : ℕ) : ℤ)) (t : 4*|B.wt| < ((2*h : ℕ) : ℤ))
    (u : 4*|C.wt| < ((2*h : ℕ) : ℤ)) (v : 4*|D.wt| < ((2*h : ℕ) : ℤ))
    {q : ℕ} (ha : g^A.wt = (A.val^210)^q) (hb : g^B.wt = (B.val^210)^q)
    (hc : g^C.wt = (C.val^210)^q) (hd : g^D.wt = (D.val^210)^q)
    (f : ℤ → ℂ) : weighted A B C D f = 0 := by
  let L := min 0 A.wt + min 0 B.wt + min 0 C.wt + min 0 D.wt
  let U := max 0 A.wt + max 0 B.wt + max 0 C.wt + max 0 D.wt
  have hw : U-L < ((2*h : ℕ) : ℤ) := by
    unfold U L
    linarith [width A.wt,width B.wt,width C.wt,width D.wt]
  have e (i : ℤ) (hi : L ≤ i ∧ i ≤ U) : index (2*h) g L (g^i) = i :=
    index_eq hN hg (by omega)
  have hh := test_vanishes hN hg A.root B.root C.root D.root r
    (fun z => f (index (2*h) g L (z^q)))
  have gn := hg.ne_zero hN.ne'
  simp only [test,mul_pow,←ha,←hb,←hc,←hd,one_pow,←zpow_add₀ gn] at hh
  rw [show (1 : ℂ) = g^(0 : ℤ) by rw [zpow_zero]] at hh
  simp only [e 0 (by unfold L U; omega),e A.wt (by unfold L U; omega),
    e B.wt (by unfold L U; omega),e C.wt (by unfold L U; omega),e D.wt (by unfold L U; omega),
    e (A.wt+B.wt+C.wt) (by unfold L U; omega),e (A.wt+B.wt+D.wt) (by unfold L U; omega),
    e (A.wt+C.wt+D.wt) (by unfold L U; omega),e (B.wt+C.wt+D.wt) (by unfold L U; omega),
    e (A.wt+B.wt+C.wt+D.wt) (by unfold L U; omega)] at hh
  exact hh


/-- A four-term cotangent relation without a cancelling pair and with two
nonsquares of distinct squares has bounded common order. -/
theorem bounded (hN : 0 < 2*h) (hg : IsPrimitiveRoot g (2*h))
    (ha : a^(2*h) = 1) (hb : b^(2*h) = 1) (hc : c^(2*h) = 1) (hd : d^(2*h) = 1)
    (ha' : a^h ≠ 1) (hb' : b^h ≠ 1) (hne : a^2 ≠ b^2)
    (hc' : c ≠ 1) (hd' : d ≠ 1)
    (hf : a*b ≠ 1 ∧ a*c ≠ 1 ∧ a*d ≠ 1 ∧ b*c ≠ 1 ∧ b*d ≠ 1 ∧ c*d ≠ 1)
    (r : rel a b c d = 0) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 256 ∧
      a^(210*q) = 1 ∧ b^(210*q) = 1 ∧ c^(210*q) = 1 ∧ d^(210*q) = 1 := by
  obtain ⟨q,hq,hq',⟨i,hi,hi'⟩,⟨j,hj,hj'⟩,⟨k,hk,hk'⟩,⟨l,hl,hl'⟩⟩ :=
    four_lifts hN hg ha hb hc hd
  refine ⟨q,hq,hq',?_⟩
  by_contra he
  have hm : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 ∨ l ≠ 0 := by
    by_contra! hz
    exact he (by simp only [pow_mul,←hi',←hj',←hk',←hl',hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,
      zpow_zero,and_self])
  let A : Letter h := ⟨a,i,ha,norm_eq_one_of_pow_eq_one ha hN.ne',
    fun e => ha' (by rw [e,one_pow])⟩
  let B : Letter h := ⟨b,j,hb,norm_eq_one_of_pow_eq_one hb hN.ne',
    fun e => hb' (by rw [e,one_pow])⟩
  let C : Letter h := ⟨c,k,hc,norm_eq_one_of_pow_eq_one hc hN.ne',hc'⟩
  let D : Letter h := ⟨d,l,hd,norm_eq_one_of_pow_eq_one hd hN.ne',hd'⟩
  apply Circuit.impossible (a := A) (b := B) (c := C) (d := D)
  refine ⟨lifts_vanish hN hg r hi hj hk hl hi' hj' hk' hl',hm,hf,?_⟩
  intro w hu hv _ _
  exact hne ((Or.resolve_left hu ha').trans (Or.resolve_left hv hb').symm)

end Cot

end Directions
