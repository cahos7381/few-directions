/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SecantMove
public import Power31.Angular.AnchorTransfer

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- One hinge of the primitive of an empirical CDF. -/
def bend (u x : ℝ) := max (u-x) 0

def ramp (u v x : ℝ) := (bend v x - bend u x)/(v-u)

def mean (a n : ℕ) (F : ℕ → ℝ) := (∑ i ∈ bar a n, F i)/n

def primitive (f : ℕ → ℝ) (a n : ℕ) (u : ℝ) := mean a n (fun i => bend u (f i))

def signed (a n : ℕ) (Q : ℕ → Prop) (F : ℕ → ℝ) :=
  ∑ i ∈ (bar a n).filter Q, (F i - mean a n F)

def remainder (f : ℕ → ℝ) (a n : ℕ) (Q : ℕ → Prop) (u : ℝ) :=
  signed a n Q (fun i => bend u (f i))

variable {a n : ℕ} {x u v : ℝ} {Q : ℕ → Prop} {f : ℕ → ℝ}

theorem ramp_left (h : u < v) (hx : x ≤ u) : ramp u v x = 1 := by
  rw [ramp,bend,bend,max_eq_left (sub_nonneg.mpr (hx.trans h.le)),max_eq_left (sub_nonneg.mpr hx),
    sub_sub_sub_cancel_right,div_self (sub_pos.mpr h).ne']

theorem ramp_right (h : u < v) (hx : v ≤ x) : ramp u v x = 0 := by
  rw [ramp,bend,bend,max_eq_right (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr (h.le.trans hx)),sub_self,zero_div]

theorem ramp_range (h : u < v) (x : ℝ) : 0 ≤ ramp u v x ∧ ramp u v x ≤ 1 := by
  rcases le_or_gt x u with he|he
  · simp [ramp_left h he]
  rcases le_or_gt v x with hh|hh
  · simp [ramp_right h hh]
  rw [ramp,bend,bend,max_eq_left (sub_nonneg.mpr hh.le),
    max_eq_right (sub_nonpos.mpr he.le),sub_zero]
  exact ⟨div_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr h.le),
    div_le_one_of_le₀ (by linarith) (sub_nonneg.mpr h.le)⟩

theorem mean_sub (a n : ℕ) (F G : ℕ → ℝ) :
    mean a n (fun i => F i - G i) = mean a n F - mean a n G := by
  rw [mean,mean,mean,sum_sub_distrib,sub_div]

theorem mean_const (a n : ℕ) (hn : 0 < n) (x : ℝ) :
    mean a n (fun _ => x) = x := by
  rw [mean,sum_const,bar_size,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem mean_mono {F G : ℕ → ℝ} (h : ∀ i ∈ bar a n, F i ≤ G i) :
    mean a n F ≤ mean a n G :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem mean_mul (a n : ℕ) (c : ℝ) (F : ℕ → ℝ) :
    mean a n (fun i => F i*c) = mean a n F * c := by
  rw [mean,mean,←sum_mul]
  ring

theorem signed_eq (a n : ℕ) (Q : ℕ → Prop) (F : ℕ → ℝ) :
    signed a n Q F = (∑ i ∈ (bar a n).filter Q, F i) - hits Q a n * mean a n F := by
  rw [signed,sum_sub_distrib,sum_const,nsmul_eq_mul,hits]

theorem signed_sub (a n : ℕ) (Q : ℕ → Prop) (F G : ℕ → ℝ) :
    signed a n Q (fun i => F i - G i) = signed a n Q F - signed a n Q G := by
  simp only [signed_eq,mean_sub,sum_sub_distrib]
  ring

theorem sec_mean (f : ℕ → ℝ) (a n : ℕ) (u v : ℝ) :
    sec (primitive f a n) u v = mean a n (fun i => ramp u v (f i)) := by
  rw [sec,primitive,primitive,mean,mean,mean]
  simp only [ramp,sum_div_const,sum_sub_distrib]
  ring

theorem sec_signed (f : ℕ → ℝ) (a n : ℕ) (Q : ℕ → Prop) (u v : ℝ) :
    sec (remainder f a n Q) u v = signed a n Q (fun i => ramp u v (f i)) := by
  rw [sec,remainder,remainder,signed_eq,signed_eq,signed_eq,←sec_mean,sec,primitive,primitive]
  simp only [ramp,sum_div_const,sum_sub_distrib]
  ring

theorem sec_mean_range (f : ℕ → ℝ) (a n : ℕ) (h : u < v) :
    0 ≤ sec (primitive f a n) u v ∧ sec (primitive f a n) u v ≤ 1 := by
  rw [sec_mean]
  by_cases hn : n = 0
  · simp [hn,mean]
  constructor
  · simpa only [mean_const a n (by omega)] using mean_mono (a:=a) (n:=n)
      (F:=fun _ => 0) (G:=fun i => ramp u v (f i)) (fun _ _ => (ramp_range h _).1)
  simpa only [mean_const a n (by omega)] using mean_mono (a:=a) (n:=n)
    (G:=fun _ => 1) (F:=fun i => ramp u v (f i)) (fun _ _ => (ramp_range h _).2)

end Directions.BandGap.Lift.Polar
