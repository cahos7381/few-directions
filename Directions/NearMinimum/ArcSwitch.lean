module

public import Directions.Occupancy.EvenFour

/-!
# Switches on a half-circle of exponents

An index i selects either i or its antipode i+a. In units of minus a
power of g, the radii cover one parity, and distinct pairs give sums
of the selected exponents modulo 2a. Two choices leave just one gap.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Phase

variable {a j : ℕ} {f : ℕ → ℕ}

/-- Choose exactly one power from each antipodal pair. -/
def Choice (a : ℕ) (f : ℕ → ℕ) : Prop := ∀ i < a, f i = i ∨ f i = a+i

/-- The exponent j occurs after including the centre. -/
def Hit (a : ℕ) (f : ℕ → ℕ) (j : ℕ) : Prop :=
  j % 2 = a % 2 ∨
    ∃ i < a, ∃ k < a, i ≠ k ∧ (f i + f k = j ∨ f i + f k = 2*a+j)

theorem identity_hit (ha : 4 ≤ a) (he : Even a) (hj : j < 2*a) :
    Hit a id j ↔ j ≠ 2*a-1 := by
  rw [Nat.even_iff] at he
  simp only [Hit,id_eq]
  constructor
  · rintro (h|⟨i,hi,k,hk,hik,h⟩) <;> omega
  intro hn
  by_cases h : j%2 = a%2
  · exact Or.inl h
  let i := min j (a-1)
  right
  refine ⟨i,?_,j-i,?_,?_,Or.inl ?_⟩ <;> unfold i <;> omega

/-- Move the point at exponent a−3 to its antipode. -/
def switch (a i : ℕ) : ℕ := if i = a-3 then a+i else i

theorem switch_choice (a : ℕ) : Choice a (switch a) := by
  intro i hi
  unfold switch
  split <;> simp

theorem switch_hit (ha : 7 ≤ a) (ho : Odd a) (hj : j < 2*a) :
    Hit a (switch a) j ↔ j ≠ 2*a-4 := by
  rw [Nat.odd_iff] at ho
  constructor
  · rintro (h|⟨i,hi,k,hk,hik,h⟩)
    · omega
    unfold switch at h
    split at h <;> split at h <;> omega
  intro hn
  by_cases h : j%2 = a%2
  · exact Or.inl h
  right
  by_cases h0 : j = 0
  · refine ⟨3,by omega,a-3,by omega,by omega,Or.inr ?_⟩
    rw [switch,ite_eq_right (by omega),switch,ite_eq_left rfl]
    omega
  by_cases hl : j = 2*a-2
  · refine ⟨1,by omega,a-3,by omega,by omega,Or.inl ?_⟩
    rw [switch,ite_eq_right (by omega),switch,ite_eq_left rfl]
    omega
  by_cases hm : j = a-3
  · refine ⟨1,by omega,j-1,by omega,by omega,Or.inl ?_⟩
    rw [switch,ite_eq_right (by omega),switch,ite_eq_right (by omega)]
    omega
  by_cases hs : j < a
  · refine ⟨0,by omega,j,hs,by omega,Or.inl ?_⟩
    rw [switch,ite_eq_right (by omega),switch,ite_eq_right hm,zero_add]
  refine ⟨a-1,by omega,j-(a-1),by omega,by omega,Or.inl ?_⟩
  rw [switch,ite_eq_right (by omega),switch,ite_eq_right (by omega)]
  omega

theorem even_generator (ha : 4 ≤ a) (he : Even a) :
    ∃ g : ℂ, IsPrimitiveRoot g (2*a) ∧ g.re < 0 := by
  let u := exp (2 * Real.pi * I / (2*a : ℕ))
  have hu : IsPrimitiveRoot u (2*a) := isPrimitiveRoot_exp _ (by omega)
  refine ⟨u^(a+1),hu.pow_of_coprime _ ((Nat.coprime_two_right.mpr he.add_one).mul_right
    (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))),?_⟩
  rw [pow_succ,half_neg hu (by omega),neg_one_mul,neg_re,neg_lt_zero]
  have hx : 2 * (Real.pi : ℂ) * I / (2*a : ℕ) = ((Real.pi / (a : ℝ) : ℝ) : ℂ) * I := by
    push_cast
    ring
  unfold u
  rw [hx,exp_ofReal_mul_I_re]
  apply Real.cos_pos_of_mem_Ioo
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hp := Real.pi_pos
  constructor
  · exact lt_trans (neg_lt_zero.mpr (by positivity)) (by positivity)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < a)]
  nlinarith

end Phase

end Directions
