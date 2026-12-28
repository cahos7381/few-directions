module

public import Directions.Occupancy.SweepRadicals
public import Directions.Occupancy.SweepTies

/-!
# Ordering every pair of branches by finitely many signs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical

variable {x y a b c u v w r s : ℝ} {i j m n : ℕ}

open Polynomial

variable {P Q S T U V : ℝ[X]}

/-- The height exists only when the denominator is nonzero and the discriminant
is nonnegative. Undefined heights are placed below every actual height. -/
structure Branch where
  p : ℝ[X]
  q : ℝ[X]
  t : ℝ[X]
  dp : p.natDegree ≤ 2
  dq : q.natDegree ≤ 2
  dt : t.natDegree ≤ 1

namespace Branch

variable (f g : Branch)

def valid (x : ℝ) := 0 ≤ f.q.eval x ∧ f.t.eval x ≠ 0

def value (x : ℝ) := (f.p.eval x + Real.sqrt (f.q.eval x)) / f.t.eval x

def height (x : ℝ) := if f.valid x then Real.exp (f.value x) else 0

theorem hits : f.height x = Real.exp y ↔ f.valid x ∧ f.value x = y := by
  by_cases h : f.valid x
  · simp [height,h]
  simp [height,h,(Real.exp_pos y).ne]

theorem difference (hf : f.valid x) (hg : g.valid x) :
    f.value x - g.value x =
      twoRad (f.p*g.t-g.p*f.t) g.t f.q (-f.t) g.q x / (f.t.eval x*g.t.eval x) := by
  simp only [value,twoRad,oneRad,eval_sub,eval_mul,eval_neg]
  field_simp [hf.2,hg.2]
  ring

theorem guard : Guard 39 (fun x y => f.height x < g.height x ↔ f.height y < g.height y) := by
  have hd : (f.p*g.t-g.p*f.t).natDegree ≤ 3 :=
    deg_minus (deg_times f.dp g.dt) (deg_times g.dp f.dt)
  have ht : (-f.t).natDegree ≤ 1 := by simpa using f.dt
  have h := two_guard hd g.dt f.dq ht g.dq
  refine ((((poly_guard f.q f.dq).and (poly_guard g.q g.dq)).and
    ((poly_guard f.t f.dt).and (poly_guard g.t g.dt))).and h).imp (by decide) ?_
  rintro x y ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,he⟩
  have ha : f.valid x ↔ f.valid y := and_congr (Same.nonneg h₁) (Same.nz h₃)
  have hb : g.valid x ↔ g.valid y := and_congr (Same.nonneg h₂) (Same.nz h₄)
  by_cases hf : f.valid x
  · by_cases hg : g.valid x
    · have hk : Same (f.value x-g.value x) (f.value y-g.value y) := by
        rw [f.difference g hf hg,f.difference g (ha.mp hf) (hb.mp hg)]
        exact (he h₁ h₂ hf.1 hg.1).div (Same.mul h₃ h₄)
      simpa only [height,ite_eq_left hf,ite_eq_left hg,ite_eq_left (ha.mp hf),
        ite_eq_left (hb.mp hg),Real.exp_lt_exp,sub_neg] using hk.1
    simp [height,hf,ha.mp hf,hg,hb.not.mp hg,not_lt_of_ge (Real.exp_pos _).le]
  by_cases hg : g.valid x
  · simp [height,hf,ha.not.mp hf,hg,hb.mp hg,Real.exp_pos]
  simp [height,hf,ha.not.mp hf,hg,hb.not.mp hg]

theorem stable {X : ℕ → ℝ} (h : Monotone X) (n : ℕ) :
    travel (fun t => if f.height (X t) < g.height (X t) then 1 else 0) n ≤ 78 :=
  crossings (P := fun x => f.height x < g.height x) (f.guard g) h n

end Branch

end Sweep

end Directions
