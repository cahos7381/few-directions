/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGAmplify
public import Lehmer31.Complex.CGExternal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! An explicit bound for any fixed multiplier with exponential binary growth. -/

def cost (k r : ℕ) : ℝ := 1 + Real.log (1 + (k:ℝ)/r)
def budget (a : ℝ) : ℝ := 1 + 1 / Real.log a

theorem cost_lower (k r : ℕ) : 1 ≤ cost k r :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem budget_lower {a : ℝ} (ha : 1<a) : 1 ≤ budget a :=
  le_add_of_nonneg_right (div_nonneg zero_le_one (Real.log_pos ha).le)

theorem length_choice {a : ℝ} (ha : 1<a) (k : ℕ) {r : ℕ} (hr : 0<r) :
    ∃ d : ℕ, 0<d ∧ (d:ℝ) ≤ budget a * cost k r ∧ 2*(k:ℝ)<a^d*r := by
  let t := budget a * cost k r
  have hl : 1≤t := one_le_mul_of_one_le_of_one_le (budget_lower ha) (cost_lower _ _)
  refine ⟨⌊t⌋₊,Nat.floor_pos.mpr hl,Nat.floor_le (zero_le_one.trans hl),?_⟩
  by_contra! h
  have hr' : 0<(r:ℝ) := by positivity
  have hh : 0<a := by linarith
  have he : a^⌊t⌋₊ ≤ 2*(1+(k:ℝ)/r) := by field_simp;linarith
  have hi := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)] at hi
  have hb : (⌊t⌋₊:ℝ) * Real.log a ≤ cost k r := by
    unfold cost
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hb' := (le_div_iff₀ (Real.log_pos ha)).mpr hb
  have hv : t = cost k r + cost k r/Real.log a := by unfold t budget;ring
  linarith [cost_lower k r,Nat.lt_floor_add_one t]

theorem fixed_estimate {S : Finset Chart} {A : Finset ℂ} {e : ℕ}
    (hs : Active S) (h : ∀ z∈S, Near A e (act z)) {g : Chart} (hg : g∈S)
    {a : ℝ} (ha : 1<a) (hw : ∀ n : ℕ, a^n ≤ ((digits 2 g.1 n).card:ℝ)) :
    (A.card:ℝ) ≤ (456 * budget a) * e * cost A.card S.card := by
  obtain ⟨d,hd,hu,hl⟩ := length_choice ha A.card (zero_lt_one.trans hs.card)
  have hk : A.card ≤ 456*e*d := by
    by_contra! hn
    apply hl.not_ge
    refine (mul_le_mul_of_nonneg_right (hw d) (by positivity : 0≤(S.card:ℝ))).trans ?_
    exact_mod_cast growth_test hs h hg hd hn
  calc
    (A.card:ℝ) ≤ 456*e*(d:ℝ) := by exact_mod_cast hk
    _ ≤ 456*e*(budget a * cost A.card S.card) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

def AffineGap : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ (S : Finset Chart) (A : Finset ℂ) (e : ℕ),
    Active S → (∀ z∈S, Near A e (act z)) →
    (A.card:ℝ) ≤ C * e * cost A.card S.card

theorem affine_of_growth (h : BinaryGrowth) : AffineGap := by
  obtain ⟨a,ha,h⟩ := h
  have := budget_lower ha
  refine ⟨456 * budget a,by linarith,fun S A e hs he => ?_⟩
  obtain ⟨g,hg,hi⟩ := hs.multiplier
  exact fixed_estimate hs he hg ha (h _ (hs.regular g hg) hi)

theorem affine_of_lehmer (h : Lehmer) : AffineGap :=
  affine_of_growth (growth_of_bound (lehmer_nontorsion h))

end ComplexGap

end Directions.Critical
