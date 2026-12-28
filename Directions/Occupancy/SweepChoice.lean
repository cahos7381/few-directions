module

public import Directions.Occupancy.SweepConic

/-!
# Selecting a branch which keeps half of a prescribed set of hits
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical
open Corners

variable {x y z p : ℂ} {q : Coeff} {A O : Finset ℂ}

namespace Equation

theorem simple (hc : q 2 = 0) :
    IsHit (straight q) p ↔ (slopeY q).eval p.re ≠ 0 ∧ eval p q = 0 := by
  rw [form,hc,IsHit,Branch.hits]
  simp only [Branch.valid,Branch.value,straight,Polynomial.eval_zero,le_refl,true_and,
    Polynomial.eval_neg,Real.sqrt_zero,add_zero,zero_mul,zero_add]
  refine and_congr_right fun h => ?_
  rw [div_eq_iff h]
  constructor <;> intro hh <;> linarith

theorem vertical (hc : q 2 = 0) (hq : q ≠ 0)
    (hi : Set.InjOn re ↑A) (ha : ∀ p ∈ A, eval p q = 0) :
    (A.filter fun p => (slopeY q).eval p.re = 0).card ≤ 1 ∨ A.card ≤ 2 := by
  by_cases hs : A.card ≤ 2
  · exact .inr hs
  left
  by_contra! he
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp he
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  simp only [slopeY,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at hu' hv'
  have h₁ : q 1 = 0 := (mul_eq_zero.mp (show q 1*(u.re-v.re) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr (show u.re ≠ v.re from fun h => hne (hi hu hv h)))
  have h₄ : q 4 = 0 := by rw [h₁,zero_mul,zero_add] at hu';exact hu'
  have h (p) (hp : p ∈ A) : q 0*p.re^2+q 3*p.re+q 5 = 0 := by
    have hh := ha _ hp
    rw [form] at hh
    simpa [slopeY,freeY,h₁,hc,h₄] using hh
  obtain ⟨a,ha,b,hb,c,hc',hab,hac,hbc⟩ := two_lt_card.mp (not_le.mp hs)
  obtain ⟨h₀,h₃,h₅⟩ := Grid.quadratic_vanish
    (show a.re ≠ b.re from fun e => hab (hi ha hb e))
    (show a.re ≠ c.re from fun e => hac (hi ha hc' e))
    (show b.re ≠ c.re from fun e => hbc (hi hb hc' e))
    (h _ ha) (h _ hb) (h _ hc')
  exact hq (by funext i;fin_cases i <;> simp [h₀,h₁,hc,h₃,h₄,h₅])

theorem select (hq : q ≠ 0) (hi : Set.InjOn re ↑A) (ha : ∀ p ∈ A, eval p q = 0) :
    ∃ f : Branch, (∀ p, IsHit f p → eval p q = 0) ∧
      A.card ≤ 2*(A.filter (IsHit f)).card + 2 := by
  by_cases hc : q 2 = 0
  · refine ⟨straight q,fun p hp => ((simple hc).mp hp).2,?_⟩
    rcases vertical hc hq hi ha with h|h
    · have hs : (A.filter fun p => ¬(slopeY q).eval p.re = 0) ⊆ A.filter (IsHit (straight q)) := by
        intro p hp
        obtain ⟨hp,hp'⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hp,(simple hc).mpr ⟨hp',ha _ hp⟩⟩
      have := card_le_card hs
      have := card_filter_add_card_filter_not (s := A) (fun p => (slopeY q).eval p.re = 0)
      omega
    omega
  have hu : A ⊆ A.filter (IsHit (up q)) ∪ A.filter (IsHit (down q)) := by
    intro p hp
    rcases both hc (ha p hp) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
  have h := (card_le_card hu).trans (card_union_le ..)
  rcases le_total (A.filter (IsHit (up q))).card (A.filter (IsHit (down q))).card with he|he
  · exact ⟨down q,fun _ hh => real_hit hc (.inr hh),by omega⟩
  exact ⟨up q,fun _ hh => real_hit hc (.inl hh),by omega⟩

end Equation

end Sweep

end Directions
