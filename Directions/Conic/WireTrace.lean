module

public import Directions.Conic.WireSlide

/-!
# A single scalar recurrence for all projections of a path
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}


variable {Q : ℕ → ℂ} {α β γ : ℝ}

/-- Comparing the chords of lengths three and four forces the two multipliers
of length three to agree. -/
theorem multipliers (hd : turn y z a ≠ 0)
    (h₁ : α • (z-y) = a-x) (h₂ : β • (a-z) = b-y) (h₃ : γ • (a-y) = b-x) : α=β := by
  have h₁r := congrArg re h₁
  have h₁i := congrArg im h₁
  have h₂r := congrArg re h₂
  have h₂i := congrArg im h₂
  have h₃r := congrArg re h₃
  have h₃i := congrArg im h₃
  simp only [smul_re,smul_im,smul_eq_mul,sub_re,sub_im] at h₁r h₁i h₂r h₂i h₃r h₃i
  apply mul_right_cancel₀ hd
  simp only [turn,det,sub_re,sub_im]
  linear_combination (a.im-y.im)*(h₁r+h₂r-h₃r) - (a.re-y.re)*(h₁i+h₂i-h₃i)

theorem Chord.uniform (h : Chord Q n) (hg : General X) (hq : Distinct X Q n)
    (hn : 3≤n) : ∃ α : ℝ, ∀ i, i+3≤n →
      α • (Q (i+2)-Q (i+1))=Q (i+3)-Q i := by
  obtain ⟨α,ha⟩ := h 0 2 (by omega) (by omega)
  refine ⟨α,fun i hi => ?_⟩
  induction i with
  | zero => exact ha
  | succ i ih =>
    obtain ⟨β,hb⟩ := h (i+1) (i+3) (by omega) (by omega)
    obtain ⟨γ,hc⟩ := h i (i+3) (by omega) (by omega)
    have hd := hg.turn_ne (hq.mem (i+1) (by omega)) (hq.mem (i+2) (by omega))
      (hq.mem (i+3) (by omega)) (hq.ne (by omega) (by omega)).symm
      (hq.ne (by omega) (by omega)).symm (hq.ne (by omega) (by omega)).symm
    rw [multipliers hd (ih (by omega)) hb hc]
    exact hb

def proj (a b : ℝ) (x : ℂ) := a*x.re+b*x.im

def Law (Q : ℕ → ℂ) (n : ℕ) (c : ℝ) :=
  ∀ a b : ℝ, Rec (dif (proj a b ∘ Q)) c n

theorem Chord.law (h : Chord Q (n+1)) (hg : General X) (hq : Distinct X Q (n+1))
    (hn : 2≤n) : ∃ α, Law Q n α := by
  obtain ⟨α,ha⟩ := h.uniform hg hq (by omega)
  refine ⟨α-1,?_⟩
  intro a b i hi
  have hr := congrArg re (ha i (by omega))
  have him := congrArg im (ha i (by omega))
  simp only [smul_re,smul_im,smul_eq_mul,sub_re,sub_im] at hr him
  simp only [dif,Function.comp_apply,proj]
  linear_combination -a*hr - b*him

theorem Law.restrict (h : Law Q n α) (hi : i+m≤n) : Law (win Q i) m α := by
  intro a b j hj
  simpa only [dif,Function.comp_apply,win,Nat.add_assoc] using h a b (i+j) (by omega)

end Wiring

end Directions
