/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Models.AtlasArithmetic
public import Atlas31.Invariant.MomentAffine

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

namespace Moment

/-! Exact interval comparisons in each quadratic field. Each coordinate
denominator in the present data divides 30. Scale determinants by 900. -/

structure Z where
  a : ℤ
  b : ℤ

namespace Z

def value (d : ℕ) (x : Z) : ℝ := x.a + x.b * Real.sqrt d
def plus (x y : Z) : Z := ⟨x.a+y.a, x.b+y.b⟩
def minus (x y : Z) : Z := ⟨x.a-y.a, x.b-y.b⟩
def times (x : Z) (m : ℤ) : Z := ⟨x.a*m,x.b*m⟩
def sq (d : ℕ) (x : Z) : Z := ⟨x.a*x.a+d*x.b*x.b,2*x.a*x.b⟩
def pos (d : ℕ) (x : Z) : Bool :=
  if 0 < x.a then decide (0 ≤ x.b ∨ (d:ℤ)*x.b*x.b < x.a*x.a)
  else decide (0 < x.b ∧ x.a*x.a < (d:ℤ)*x.b*x.b)

variable {d : ℕ} {x y : Z}

theorem add_val (d : ℕ) (x y : Z) :
    (x.plus y).value d = x.value d + y.value d := by
  unfold value plus
  push_cast
  ring

theorem sub_val (d : ℕ) (x y : Z) :
    (x.minus y).value d = x.value d - y.value d := by
  unfold value minus
  push_cast
  ring

theorem times_val (d : ℕ) (x : Z) (m : ℤ) :
    (x.times m).value d = x.value d * m := by
  unfold value times
  push_cast
  ring

theorem sq_val (d : ℕ) (x : Z) :
    (sq d x).value d = (x.value d)^2 := by
  unfold value sq
  push_cast
  linear_combination - (x.b:ℝ)^2 * Real.sq_sqrt (Nat.cast_nonneg d)

theorem pos_sound (h : x.pos d = true) : 0 < x.value d := by
  have hs : ((x.b:ℝ) * Real.sqrt d)^2 = (d:ℝ) * x.b * x.b := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
    ring
  unfold value
  unfold pos at h
  split at h
  next ha =>
    have h₁ : 0 < (x.a:ℝ) := by exact_mod_cast ha
    rcases of_decide_eq_true h with hb|hb
    · exact add_pos_of_pos_of_nonneg h₁
        (mul_nonneg (by exact_mod_cast hb) (Real.sqrt_nonneg _))
    have h₂ : (d:ℝ)*x.b*x.b < (x.a:ℝ)*x.a := by exact_mod_cast hb
    nlinarith only [hs,h₁,h₂]
  next =>
    obtain ⟨hb,hc⟩ := of_decide_eq_true h
    have h₁ : 0 ≤ (x.b:ℝ)*Real.sqrt d := mul_nonneg (by exact_mod_cast hb.le) (Real.sqrt_nonneg _)
    have h₂ : (x.a:ℝ)*x.a < (d:ℝ)*x.b*x.b := by exact_mod_cast hc
    nlinarith only [hs,h₁,h₂]

def total (f : V → Z) : List V → Z
  | [] => ⟨0,0⟩
  | p::ps => (f p).plus (total f ps)

theorem total_val (d : ℕ) (f : V → Z) (L : List V) :
    (total f L).value d = (L.map (fun p => (f p).value d)).sum := by
  induction L with
  | nil => simp [value,total]
  | cons p ps ih => simp only [total,add_val,ih,List.map_cons,List.sum_cons]

end Z

def scaleOK (p : V) : Bool := decide (p.den * (30 / p.den) = 30)

def gram (d : ℕ) (p q : V) : Z :=
  (Z.mk (V.da d p q) (V.db p q)).times ((30/p.den)*(30/q.den))

theorem scale_eq {p : V} (h : scaleOK p = true) :
    (p.den:ℝ) * ((30/p.den : ℤ):ℝ) = 30 := by
  have ha : p.den * (30/p.den) = 30 := of_decide_eq_true h
  exact_mod_cast ha

theorem gram_val {p q : V} (d : ℕ) (hp : scaleOK p = true) (hq : scaleOK q = true) :
    (gram d p q).value d = 900*det (p.eval d) (q.eval d) := by
  have a := scale_eq hp
  have b := scale_eq hq
  have a' : (p.den:ℝ) ≠ 0 := fun h => by rw [h,zero_mul] at a;norm_num at a
  have b' : (q.den:ℝ) ≠ 0 := fun h => by rw [h,zero_mul] at b;norm_num at b
  rw [gram,Z.times_val,V.det_eval,←mul_div_assoc]
  rw [eq_div_iff (mul_ne_zero a' b')]
  simp only [Z.value,Int.cast_mul]
  generalize (V.da d p q:ℝ) + V.db p q * Real.sqrt d = r
  calc
    _ = r * ((p.den:ℝ)*((30/p.den:ℤ):ℝ)) * ((q.den:ℝ)*((30/q.den:ℤ):ℝ)) := by ring
    _ = _ := by rw [a,b];ring

end Moment

end Atlas

end Directions.Critical
