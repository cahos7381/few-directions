/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.NoCollapseInput
public import Power31.Angular.SmoothChord

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Finite iteration of an approximate translation of interval masses
-/

namespace Coarse

variable {G : ℝ → ℝ} {A B X Y H p q r t u v x y s d e h η ε δ ζ τ σ ρ S : ℝ}
  {T : Table} {f : ℕ → ℝ} {i j k a b n m w l z Q N U : ℕ}


def inc (G : ℝ → ℝ) (x y : ℝ) := G y - G x

structure Motion (G : ℝ → ℝ) (A B h p q e : ℝ) : Prop where
  fst : 0 ≤ p ∧ p ≤ 1
  snd : 0 ≤ q ∧ q ≤ 1
  normalized : p=1 ∨ q=1
  moves : ∀ x y : ℝ, A ≤ x → x ≤ y → y+h ≤ B →
    |p*inc G x y-q*inc G (x+h) (y+h)| ≤ e

theorem motion_of_ratios {p' : ℝ} (hp : 0 < p) (hp' : 0 < p') (hu : p*p'=1)
    (he : 0 ≤ e)
    (h₁ : ∀ x y, A ≤ x → x ≤ y → y+h ≤ B →
      inc G x y ≤ p*(inc G (x+h) (y+h)+4*e)+e)
    (h₂ : ∀ x y, A ≤ x → x ≤ y → y+h ≤ B →
      inc G (x+h) (y+h) ≤ p'*(inc G x y+4*e)+e) :
    ∃ r t, Motion G A B h r t (5*e) := by
  rcases le_total p 1 with h|h'
  · refine ⟨1,p,⟨le_of_lt zero_lt_one,le_rfl⟩,⟨hp.le,h⟩,Or.inl rfl,?_⟩
    intro x y hx hy hb
    have hl := h₁ x y hx hy hb
    have hr := mul_le_mul_of_nonneg_left (h₂ x y hx hy hb) hp.le
    rw [mul_add,←mul_assoc,hu] at hr
    rw [abs_le]
    constructor <;> linarith only [hl,hr,mul_le_of_le_one_left he h]
  have hl' : p' ≤ 1 := by linarith only [hu,mul_le_mul_of_nonneg_right h' hp'.le]
  refine ⟨p',1,⟨hp'.le,hl'⟩,⟨le_of_lt zero_lt_one,le_rfl⟩,Or.inr rfl,?_⟩
  intro x y hx hy hb
  have hl := mul_le_mul_of_nonneg_left (h₁ x y hx hy hb) hp'.le
  have hr := h₂ x y hx hy hb
  rw [mul_add,←mul_assoc,mul_comm p' p,hu] at hl
  rw [abs_le]
  constructor <;> linarith only [hl,hr,mul_le_of_le_one_left he hl']

theorem Motion.power (hm : Motion G A B h p q e) (hh : 0 ≤ h) (j : ℕ) :
    Motion G A B (j*h) (p^j) (q^j) (j*e) := by
  have hp := hm.fst
  have hq := hm.snd
  induction j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,pow_zero]
    exact ⟨⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩,Or.inl rfl,fun _ _ _ _ _ => by simp⟩
  | succ j ih =>
    refine ⟨⟨pow_nonneg hp.1 _,pow_le_one₀ hp.1 hp.2⟩,
      ⟨pow_nonneg hq.1 _,pow_le_one₀ hq.1 hq.2⟩,?_,?_⟩
    · rcases hm.normalized with rfl|rfl <;> simp
    intro x y hx hy hb
    have hh' : 0 ≤ j*h := mul_nonneg (Nat.cast_nonneg _) hh
    rw [Nat.cast_succ,add_mul,one_mul] at hb
    have h₁ := ih.moves x y hx hy (by linarith)
    have h₂ := hm.moves (x+j*h) (y+j*h) (by linarith) (by linarith) (by linarith)
    have he₁ := (abs_nonneg _).trans h₁
    have he₂ := (abs_nonneg _).trans h₂
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc x,←add_assoc y]
    rw [abs_le] at h₁ h₂ ⊢
    rw [pow_succ,pow_succ]
    constructor <;> linarith only [
      mul_le_mul_of_nonneg_left h₁.1 hp.1,mul_le_mul_of_nonneg_left h₁.2 hp.1,
      mul_le_mul_of_nonneg_left h₂.1 ih.snd.1,mul_le_mul_of_nonneg_left h₂.2 ih.snd.1,
      mul_le_of_le_one_left he₁ hp.2,
      mul_le_of_le_one_left he₂ ih.snd.2]

end Coarse

end Directions.BandGap.Lift.Polar
