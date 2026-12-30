module

public import Addenda.Angles.AngleSieveFilter

/-!
# A uniform main term and explicit error for intervals up to an endpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
variable {P Q : Finset ℕ} {n m k h a b t l p q N : ℕ}


def density (P : Finset ℕ) : ℝ := ∏ p∈P,(1-1/(p:ℝ))

theorem density_step (hn : p∉P) :
    density (insert p P)=(1-1/(p:ℝ))*density P := prod_insert hn

theorem density_range (hP : primes P) :
    1≤(2:ℝ)^P.card*density P ∧ 0≤density P ∧ density P≤1 := by
  induction P using Finset.induction_on with
  | empty => simp [density]
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self ..)
    obtain ⟨h₁,h₂,h₃⟩ := ih (fun q h => hP q (mem_insert_of_mem h))
    have hp' : 2≤(p:ℝ) := by exact_mod_cast hp.two_le
    have hpos : 0<(p:ℝ) := by linarith
    have h : 1/(p:ℝ)≤1/2 := one_div_le_one_div_of_le (by norm_num) hp'
    have hh : 0≤1/(p:ℝ) := by positivity
    rw [density_step hn,card_insert_of_notMem hn,pow_succ]
    refine ⟨h₁.trans ?_,mul_nonneg (by linarith) h₂,?_⟩
    · have hv := mul_le_mul_of_nonneg_left
        (show (1:ℝ)≤2*(1-1/(p:ℝ)) by linarith) (show 0≤(2:ℝ)^P.card*density P by positivity)
      linarith
    exact (mul_le_of_le_one_left h₂ (by linarith)).trans h₃

theorem rounded (hp : Nat.Prime p) (a : ℕ) :
    0≤(a:ℝ)/p-((a/p:ℕ):ℝ) ∧ (a:ℝ)/p-((a/p:ℕ):ℝ)≤1 := by
  have h : 0<(p:ℝ) := by exact_mod_cast hp.pos
  constructor
  · rw [sub_nonneg,le_div_iff₀ h];exact_mod_cast Nat.div_mul_le_self a p
  rw [sub_le_iff_le_add,div_le_iff₀ h,add_comm,mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hp.pos).le

theorem estimate (hP : primes P) (a : ℕ) :
    |((sift P a).card:ℝ)-a*density P|≤(2:ℝ)^P.card-1 := by
  induction P using Finset.induction_on generalizing a with
  | empty => simp [sift,Nat.card_Icc,density]
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self ..)
    have hu : primes P := fun q h => hP q (mem_insert_of_mem h)
    have h₁ := abs_le.mp (ih hu a)
    have h₂ := abs_le.mp (ih hu (a/p))
    have hc : ((sift (insert p P) a).card:ℝ)+(sift P (a/p)).card=(sift P a).card :=
      by exact_mod_cast count_step hp hn hu a
    obtain ⟨h₃,h₄⟩ := rounded hp a
    obtain ⟨_,h₅,h₆⟩ := density_range hu
    have hr := mul_nonneg h₃ h₅
    have hl := (mul_le_of_le_one_left h₅ h₄).trans h₆
    rw [density_step hn,card_insert_of_notMem hn,pow_succ,abs_le]
    simp only [div_eq_mul_inv] at hr hl ⊢
    constructor <;> linarith

end AngleSieve

end Directions
