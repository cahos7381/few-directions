module

public import Directions.Reduction.OccupancyWeight

/-!
# Charging an arbitrary point at the median projected level
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

variable {w M : ℂ → ℕ} {r t : ℕ}

theorem pay_rotate (V : Finset ℂ) (w : ℂ → ℕ) (a b c d x : ℂ) :
    pay V w a b c d x = pay V w b c a d x := by
  unfold pay
  rw [mid_rotate]

theorem pay_at (w : ℂ → ℕ) (ha : a ∈ V) (hx : x ∈ V) (hne : a ≠ x)
    (h : turn x a b * turn x a c ≤ 0) :
    pay V w a b c (code (a-x)) x = w x ∧ pay V w a b c (code (a-x)) a = w a := by
  let d := code (a-x)
  obtain ⟨hu,he⟩ := axis_spec (code_sub_mem ha hx hne)
  obtain ⟨s,hs⟩ := (code_eq_iff hu (sub_ne_zero.mpr hne)).mp he
  have hl := same_level ha hx hne
  have hd (z : ℂ) : det (axis d) z - det (axis d) a = s * turn x a z := by
    rw [turn_formula,hl,← hs]
    simp only [det,smul_re,smul_im,smul_eq_mul]
    ring
  have hm : midLevel a b c d = det (axis d) a := by
    unfold midLevel
    apply middle_first
    rw [hd,hd]
    convert mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h using 1
    ring
  have hx' : x ∈ midLine V a b c d := mem_filter.mpr ⟨hx,hl.symm.trans hm.symm⟩
  have ha' : a ∈ midLine V a b c d := mem_filter.mpr ⟨ha,hm.symm⟩
  have hh : 2 ≤ (midLine V a b c d).card := one_lt_card.mpr ⟨a,ha',x,hx',hne⟩
  exact ⟨ite_eq_left ⟨hh,hx'⟩,ite_eq_left ⟨hh,ha'⟩⟩

theorem pay_edge (w : ℂ → ℕ) (c : ℂ) (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b) :
    pay V w a b c (code (a-b)) b = w b ∧ pay V w a b c (code (a-b)) a = w a := by
  exact pay_at w ha hb hne (by simp [turn,det])

theorem three_signs (p q s : ℝ) : 0 ≤ p*q ∨ 0 ≤ q*s ∨ 0 ≤ s*p := by
  rcases le_total 0 p with h₁|h₁ <;> rcases le_total 0 q with h₂|h₂ <;>
    rcases le_total 0 s with h₃|h₃ <;>
    first | exact Or.inl (mul_nonneg h₁ h₂) | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos h₁ h₂)
          | exact Or.inr (Or.inl (mul_nonneg h₂ h₃))
          | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos h₂ h₃))
          | exact Or.inr (Or.inr (mul_nonneg h₃ h₁))
          | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos h₃ h₁))

end Occupancy
end Directions
