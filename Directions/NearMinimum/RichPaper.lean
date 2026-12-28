module

public import Directions.Occupancy.RichFraction

/-!
# A real incidence bound as the only analytic hypothesis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {C o V p' r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich


/-- Incidences for *distinct* full traces of proper conics and lines.
The two nonnegative roots encode fractional powers without a convention at zero. -/
def Incidence (s α β b : ℕ) : Prop :=
  ∀ (O : Finset ℂ) (U : Finset (Finset ℂ)), Set.InjOn re ↑O →
    (∀ X ∈ U, trace O X ∧ 5 ≤ X.card) →
    ∃ a f : ℝ, 0 ≤ a ∧ 0 ≤ f ∧
      a^s = (O.card:ℝ)^β * (U.card:ℝ)^(s-α) ∧
      f^3 = (O.card:ℝ)^2 * (U.card:ℝ)^2 ∧
      ((∑ X ∈ U, X.card : ℕ):ℝ) ≤ (b:ℝ)*(a+f+O.card+U.card)

theorem remove_powers {a : ℝ} (hα : α ≤ s) (hn : 0 < N)
    (he : a^s = (M:ℝ)^β*(N:ℝ)^(s-α)) (hh : (T:ℝ)*N ≤ (c:ℝ)*a) :
    T^s*N^α ≤ c^s*M^β := by
  have hx := pow_le_pow_left₀ (by positivity) hh s
  rw [mul_pow,mul_pow,he] at hx
  have hl : T^s*N^s ≤ c^s*(M^β*N^(s-α)) := by exact_mod_cast hx
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn (s-α))
  rwa [mul_assoc,←pow_add,Nat.add_sub_of_le hα,mul_assoc (c^s)]

theorem dominant {a f M' N' : ℝ} (b : ℕ) (h : (T:ℝ)*N ≤ 2*(b*(a+f+M'+N'))) :
    (T:ℝ)*N ≤ (8*b:ℝ)*a ∨ (T:ℝ)*N ≤ (8*b:ℝ)*f ∨
    (T:ℝ)*N ≤ (8*b:ℝ)*M' ∨ (T:ℝ)*N ≤ (8*b:ℝ)*N' := by
  by_contra! ht
  linarith only [h,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2]

theorem sum_lower {F : Finset (Finset ℂ)} (hl : ∀ X ∈ F, T ≤ 2*X.card) :
    T*F.card ≤ 2*∑ X ∈ F, X.card := by
  rw [mul_sum]
  simpa only [sum_const,smul_eq_mul,mul_comm F.card] using sum_le_sum hl


theorem Incidence.estimate {b : ℕ} (u : Incidence s α β b) (ha : α ≤ s)
    (hb : 0<b) : Estimate s α β (100*b) := by
  intro O U T hi ht hq hl
  by_cases hN : 0<U.card
  · obtain ⟨a,f,_,_,he,hf,hu⟩ := u O U hi (fun X hx =>
      ⟨(hl X hx).1,by have := (hl X hx).2;omega⟩)
    have hh : (T:ℝ)*U.card ≤ 2*((∑ X ∈ U, X.card : ℕ):ℝ) := by
      exact_mod_cast sum_lower (F:=U) (T:=T) (fun X hx => (hl X hx).2)
    have h' := hh.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
    have h₀ : 8*b ≤ 100*b := by omega
    rcases dominant b h' with h|h|h|h
    · left
      have hl := remove_powers (c:=8*b) (T:=T) ha hN he (by push_cast;exact h)
      exact hl.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₀ _))
    · right
      have hl := remove_powers (c:=8*b) (T:=T) (α:=1) (s:=3) (by decide) hN
        (β:=2) (M:=O.card) hf (by push_cast;exact h)
      rw [pow_one] at hl
      exact hl.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₀ _))
    · right
      have h₁ : T*U.card ≤ 8*b*O.card := by exact_mod_cast h
      have h₂ : 10000*(8*b) ≤ (100*b)^3 := by
        linarith only [Nat.le_self_pow (by decide : 3 ≠ 0) b,Nat.zero_le b]
      linarith only [Nat.mul_le_mul hq h₁,Nat.mul_le_mul_right (O.card^2) h₂]
    have h₁ : T*U.card ≤ 8*b*U.card := by exact_mod_cast h
    have := Nat.le_of_mul_le_mul_right h₁ hN
    omega
  right
  rw [show U.card=0 by omega,mul_zero]
  omega

end Rich

end Views

end Directions
