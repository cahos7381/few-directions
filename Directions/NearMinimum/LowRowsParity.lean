module

public import Directions.NearMinimum.LowRowsPartners

/-!
# Four starts would force a common power of order prime to three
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

structure FourStarts (X A V W : Finset ℂˣ) : Prop extends SingleGap X A V W where
  count : A.card=4
  odd : Odd X.card

theorem raised_plain {z : ℂ} : z∈raised A 1 ↔ ∃ a∈A, (a:ℂ)=z := by
  simp only [mem_raised,pow_one]

namespace FourStarts
variable (h : FourStarts X A V W)
include h

theorem full : (raised A 1).card=4 := (raised_one A).trans h.count

theorem nonzero_sum : total (raised A 1)≠0 := by
  intro hz
  have ht := (h.relations h.full).top
  rw [hz,mul_zero] at ht
  have hx := (mul_eq_zero.mp ht).resolve_right h.nonzero
  obtain ⟨z,hz,hw⟩ := opposite h.full h.raised_unit hz
  obtain ⟨a,ha,rfl⟩ := raised_plain.mp hz
  obtain ⟨b,hb,he⟩ := raised_plain.mp hw
  have hr : valGap X V W a=valGap X V W b := by
    rw [h.first ha,h.first hb,he,par,par,hx]
    ring
  have hh := h.fixed_power ha hb
  have hn := h.large
  have ho : Odd (X.card-6) := by
    have ho := h.odd
    rw [Nat.odd_iff] at ho ⊢
    omega
  rw [he,ho.neg_pow,←hr,neg_mul] at hh
  exact (mul_ne_zero (pow_ne_zero _ a.ne_zero) (h.val_ne ha)) (by linear_combination hh/2)

theorem uniform (ha : a∈A) :
    (a:ℂ)^(2*(X.card-5)) =
      (total (raised A 1)/conj (total (raised A 1)))^(X.card-5) := by
  obtain ⟨hw,h₂,h₃⟩ := (h.relations h.full).symmetric h.nonzero h.nonzero_sum
  obtain ⟨z,hz,he⟩ := mate h.full h.raised_unit h₂ h₃ (raised_plain.mpr ⟨a,ha,rfl⟩)
  obtain ⟨b,hb,rfl⟩ := raised_plain.mp hz
  rw [←he] at hw
  have hr : (a:ℂ)^(X.card-5)=(b:ℂ)^(X.card-5) := by
    apply h.fixed_scaled ha hb
    rw [h.first ha,h.first hb,hw,par,par]
    ring
  rw [←he,mul_pow,mul_comm 2,pow_mul,sq,hr]

theorem common (ha : a∈A) (hb : b∈A) :
    (a:ℂ)^(2*(X.card-5))=(b:ℂ)^(2*(X.card-5)) := (h.uniform ha).trans (h.uniform hb).symm

theorem coprime : ¬3∣2*(X.card-5) := by
  have hr := h.residue
  have hn := h.large
  omega

end FourStarts

end CompleteViews.Floor

end Directions
