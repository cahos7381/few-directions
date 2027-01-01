/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

/-! Checking small univariate polynomial identities by evaluation at a large
integer. The sum of absolute coefficients is bounded compositionally.
All the checks in this library are sound even on unrestricted input.
Exceeding the sufficient bound only causes the checker to reject. -/

def base : ℕ := 2^768

theorem base_pos : 0 < base := pow_pos (by decide : 0 < (2:ℕ)) _

/-- A polynomial represented by its integer value, an absolute coefficient
budget, and a value at the real argument t. -/
inductive Tracks (t : ℝ) : ℤ → ℕ → ℝ → Prop where
| zero : Tracks t 0 0 0
| step (a : ℤ) {n : ℤ} {m : ℕ} {x : ℝ} (h : Tracks t n m x) :
    Tracks t (a+(base:ℤ)*n) (a.natAbs+m) ((a:ℝ)+t*x)

variable {t x y : ℝ} {n n' : ℤ} {m m' : ℕ}

namespace Tracks

theorem add (h : Tracks t n m x) (k : Tracks t n' m' y) :
    ∃ r ≤ m+m', Tracks t (n+n') r (x+y) := by
  induction h generalizing n' m' y with
  | zero => exact ⟨m',by omega,by simpa only [zero_add] using k⟩
  | @step a n m x h ih =>
    cases k with
    | zero => exact ⟨a.natAbs+m,by omega,by simpa only [add_zero] using h.step a⟩
    | @step b n' m' y k =>
      obtain ⟨r,hr,h'⟩ := ih k
      refine ⟨(a+b).natAbs+r,by have := Int.natAbs_add_le a b;omega,?_⟩
      rw [show a + base*n + (b + base*n') = a+b+(base:ℤ)*(n+n') by ring,
          show (a:ℝ) + t*x + ((b:ℝ)+t*y) = ((a+b:ℤ):ℝ)+t*(x+y) by push_cast; ring]
      exact h'.step _

theorem scalar (h : Tracks t n m x) (c : ℤ) :
    Tracks t (c*n) (c.natAbs*m) (c*x) := by
  induction h with
  | zero => simpa only [mul_zero] using (Tracks.zero (t:=t))
  | @step a n m x h ih =>
    rw [show c*(a+base*n) = c*a+(base:ℤ)*(c*n) by ring,
        show (c:ℝ)*((a:ℝ)+t*x) = ((c*a:ℤ):ℝ)+t*(c*x) by push_cast;ring,
        Nat.mul_add,← Int.natAbs_mul]
    exact ih.step _

theorem neg (h : Tracks t n m x) : Tracks t (-n) m (-x) := by
  simpa using h.scalar (-1)

theorem shift (h : Tracks t n m x) : Tracks t (base*n) m (t*x) := by
  simpa using h.step 0

theorem mul (h : Tracks t n m x) (k : Tracks t n' m' y) :
    ∃ r ≤ m*m', Tracks t (n*n') r (x*y) := by
  induction h with
  | zero => exact ⟨0,by simp,by simp only [zero_mul]; exact zero⟩
  | @step a n m x h ih =>
    obtain ⟨r,hr,h'⟩ := ih
    obtain ⟨s,hs,hs'⟩ := (k.scalar a).add h'.shift
    rw [Nat.add_mul,show (a + base*n)*n' = a*n'+(base:ℤ)*(n*n') by ring,
        show ((a:ℝ)+t*x)*y=(a:ℝ)*y+t*(x*y) by ring]
    exact ⟨s,by omega,hs'⟩

theorem exact_zero (h : Tracks t n m x) (hm : m < base) (hn : n = 0) : x = 0 := by
  induction h with
  | zero => rfl
  | @step a n m x h ih =>
    have hd : (base:ℤ) ∣ a := ⟨-n,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hn⟩
    have ha : a = 0 := by
      by_contra he
      have hh := Int.natAbs_le_of_dvd_ne_zero hd he
      rw [Int.natAbs_natCast] at hh
      omega
    rw [ha,zero_add] at hn
    have e := (mul_eq_zero.mp hn).resolve_left
      (by exact_mod_cast base_pos.ne' : (base:ℤ) ≠ 0)
    rw [ha,ih (by omega) e]
    simp

end Tracks

structure Poly where
  v : ℤ
  h : ℕ

namespace Poly

def At (p : Poly) (t x : ℝ) := ∃ m ≤ p.h, Tracks t p.v m x

def ofInt (a : ℤ) : Poly := ⟨a,a.natAbs⟩
def X : Poly := ⟨base,1⟩
instance (i : ℕ) : OfNat Poly i where ofNat := ofInt i
instance : Add Poly where add p q := ⟨p.v+q.v,p.h+q.h⟩
instance : Neg Poly where neg p := ⟨-p.v,p.h⟩
instance : Sub Poly where sub p q := p + -q
instance : Mul Poly where mul p q := ⟨p.v*q.v,p.h*q.h⟩
def coeffs : List ℤ → Poly
  | [] => 0
  | a :: l => ofInt a + X * coeffs l

variable {p q : Poly}

theorem atInt (t : ℝ) (a : ℤ) : (ofInt a).At t a :=
  ⟨a.natAbs,le_rfl,by simpa only [ofInt,mul_zero,add_zero] using (Tracks.zero (t:=t)).step a⟩

theorem atX (t : ℝ) : X.At t t := by
  obtain ⟨r,hr,h⟩ := atInt t 1
  exact ⟨_,hr,by simpa [ofInt,X] using h.shift⟩

theorem At.neg (hp : p.At t x) : (-p).At t (-x) := by
  obtain ⟨m,hm,h⟩ := hp
  exact ⟨m,hm,h.neg⟩

theorem At.add (hp : p.At t x) (hq : q.At t y) : (p+q).At t (x+y) := by
  obtain ⟨m,hm,h⟩ := hp
  obtain ⟨m',hm',k⟩ := hq
  obtain ⟨r,hr,h'⟩ := h.add k
  exact ⟨r,hr.trans (Nat.add_le_add hm hm'),h'⟩

theorem At.sub (hp : p.At t x) (hq : q.At t y) : (p-q).At t (x-y) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem At.mul (hp : p.At t x) (hq : q.At t y) : (p*q).At t (x*y) := by
  obtain ⟨m,hm,h⟩ := hp
  obtain ⟨m',hm',k⟩ := hq
  obtain ⟨r,hr,h'⟩ := h.mul k
  exact ⟨r,hr.trans (Nat.mul_le_mul hm hm'),h'⟩

def vanishes (p : Poly) : Bool := p.v == 0 && decide (p.h < base)

theorem At.vanish (h : p.At t x) (hp : p.vanishes = true) : x = 0 := by
  obtain ⟨m,hm,k⟩ := h
  simp only [vanishes,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hp
  exact k.exact_zero (hm.trans_lt hp.2) hp.1

theorem At.same (h : p.At t x) (k : q.At t y) (he : (p-q).vanishes = true) :
    x = y := sub_eq_zero.mp ((h.sub k).vanish he)

end Poly

end Cert

end Directions.Critical
