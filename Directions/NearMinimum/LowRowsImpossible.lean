module

public import Directions.NearMinimum.LowRowsParity

/-!
# Exclusion of four starts at odd size
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

variable {L S U₀ : Finset ℂ} {p q f g e y₁ z₁ w₁ x₁ t₁ H μ : ℂ}

theorem zero_of_symmetric (hs : ∀ p∈S, -p∈S) : total S=0 := by
  have he : (∑ p∈S, -p)=∑ p∈S, p :=
    sum_bij (fun p _ => -p) hs (fun _ _ _ _ => neg_inj.mp)
      (fun p hp => ⟨-p,hs p hp,neg_neg p⟩) (fun _ _ => rfl)
  rw [sum_neg_distrib] at he
  unfold total
  linear_combination -he/2

namespace FourStarts
variable (h : FourStarts X A V W)
include h

theorem invariant_at (hj : j.Coprime (2*(X.card-5))) (ho : Odd j) :
    invariant (powerSum V j) (mass V^j) := by
  have hc : (raised A j).card=4 :=
    (card_image_iff.mpr fun _ ha _ hb => coprime_sep hj (h.common ha hb)).trans h.count
  apply (h.relations hc).compatible
  intro he
  apply h.nonzero_sum
  apply zero_of_symmetric
  intro z hz
  obtain ⟨a,ha,rfl⟩ := raised_plain.mp hz
  obtain ⟨b,hb,ht⟩ := mem_raised.mp (neg_mem hc h.raised_unit he (mem_raised.mpr ⟨a,ha,rfl⟩))
  have hv : b= -a := by
    apply coprime_sep hj
    · rw [Units.val_neg,(even_two_mul _).neg_pow]
      exact h.common hb ha
    rw [Units.val_neg,ho.neg_pow]
    exact ht
  exact raised_plain.mpr ⟨b,hb,by rw [hv,Units.val_neg]⟩

theorem impossible : False := by
  have hp := Nat.prime_three.coprime_iff_not_dvd.mpr h.coprime
  have h₀ := (h.relations h.full).compatible h.nonzero_sum
  have h₁ := h.invariant_at hp (by decide)
  have h₂ := h.invariant_at (hp.pow_left 2) (by decide)
  have he := vertex_cube h.toCharted 1
  have hf := vertex_cube h.toCharted 3
  simp only [mul_one,Nat.reduceMul,pow_one] at he hf
  refine no_two_steps (unit_conj (h.vertex_prod 1)) h₀ ?_ ?_
  · rw [pow_one,←he]
    exact h₁
  rw [pow_one,←he,←hf,←pow_mul]
  exact h₂

end FourStarts

end CompleteViews.Floor

end Directions
