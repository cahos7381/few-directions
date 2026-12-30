module

public import Lift30.Background.Rigidity.CloseEqualPrevious

/-!
# Multiplicative lower bound for all projected breaks
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


theorem Pair.core_exit (f : Pair S r d δ) (hg : g∈roots (2*r*d))
    (hv : v∈breaks (shadow S d) (g^d)) (he : v^2=1) : d≤(attached S d g v).card := by
  have hp := f.previous (f.label hg) hv he
  have hz := unit_ne (roots_unit f.hp hg)
  have hw := pow_ne_zero d hz
  have hm := (mem_sdiff.mp hp).1
  have ha : Trek (shadow S d) (v/g^d) (g^d) 2 := by
    refine ⟨hm,?_,?_⟩
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_trail.mp hy
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · simpa using hm
      rw [pow_one,div_mul_cancel₀ _ hw]
      exact (mem_breaks.mp hv).1
    rw [sq,←mul_assoc,div_mul_cancel₀ _ hw]
    exact (mem_breaks.mp hv).2
  have hq := ha.charge hz
  rw [f.loaded hp] at hq
  refine hq.trans (card_le_card ?_)
  intro x hx
  obtain ⟨hx',ht⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx',?_⟩
  obtain ⟨i,hi,hi'⟩ := mem_trail.mp ht
  rw [←hi']
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · have hb : v/g^d∉breaks (shadow S d) (g^d) := by
      intro h
      exact (mem_breaks.mp h).2 (by rw [div_mul_cancel₀ _ hw];exact (mem_breaks.mp hv).1)
    simp [sink,hb,div_mul_cancel₀ _ hw]
  simp [sink,div_mul_cancel₀ _ hw,hv]

theorem Pair.multiply (f : Pair S r d δ) (hg : g∈roots (2*r*d)) :
    (breaks (shadow S d) (g^d)).card*d ≤ (breaks S g).card := by
  let B := breaks (shadow S d) (g^d)
  calc
    _ = ∑ _v∈B, d := by simp [B]
    _ ≤ ∑ v∈B, (attached S d g v).card := by
      apply sum_le_sum
      intro v hv
      by_cases he : v^2=1
      · exact f.core_exit hg hv he
      exact f.full_exit hv he
    _ ≤ _ := by
      unfold attached
      rw [sum_card_fiberwise_eq_card_filter (breaks S g) B
        (fun x => sink (shadow S d) (g^d) (x^d))]
      exact card_filter_le ..

end Turn.Rim

end Directions
