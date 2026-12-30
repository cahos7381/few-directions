/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Deletion
public import Lift30.Thresholds.DropChain

/-!
# Simultaneous optimality for all prefixes of a given low-degree realization
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona
open scoped Pointwise
variable {t q p : ℕ} {P : Finset ℂ} {x y a g w : ℂ}
  {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K] {F : PlaneMap}


open Literal Turn.Petals

theorem chains {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
      General P → Over K P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ edge (k+1)*P.card →
      height P.card (Module.finrank ℚ K) ≤ 1/(k:ℝ) - ε →
      ∃ (t : ℕ) (T : PlaneMap) (g : ℂ),
        7 ≤ t ∧ Even t ∧ 2*Module.finrank ℚ K = t.totient ∧
        ‖g‖ = 1 ∧ Aperiodic g ∧ (∀ w : ℂ, IsPrimitiveRoot w t → g ∈ cyclo w) ∧
        P = chain T g t (k+1) ∧ Monotone (chain T g t) ∧
        ∀ p : ℕ, 0 < p → p ≤ k+1 →
          chain T g t p ⊆ P ∧ (chain T g t p).card = p*t ∧
          (lines (chain T g t p)).card = (2*p-1)*t ∧
          Minimum p t (Module.finrank ℚ K) := by
  obtain ⟨N,hN⟩ := full_minimum exclude hk hε
  refine ⟨N,?_⟩
  intro P K _ hg ho hn hm hd
  obtain ⟨t,F,h,hmin⟩ := hN P K hg ho hn hm hd
  obtain ⟨T,g,hu,ha,hw,he⟩ := h.chain ho (by omega)
  have ht := h.large
  refine ⟨t,T,g,ht,h.even,h.degree,hu,ha,hw,he,chain_mono ..,?_⟩
  intro p hp hp'
  exact ⟨he ▸ chain_mono T g t hp',chain_card T p (by omega) hu ha,
    chain_count T hp (by omega) hu ha,hmin p hp hp'⟩

/-- The same nested subsets work in the given coordinate field.
All direction counts here use the usual slope, with the vertical included. -/
theorem delete_layers {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
      NoThreeCollinear P → (∀ z ∈ P, z.re ∈ K ∧ z.im ∈ K) → N ≤ P.card →
      ((slopes P).card:ℝ) ≤ (2-1/(k+1:ℝ))*P.card →
      height P.card (Module.finrank ℚ K) ≤ 1/(k:ℝ) - ε →
      ∃ (t : ℕ) (A : ℕ → Finset ℂ), Even t ∧ 2*Module.finrank ℚ K = t.totient ∧
        A (k+1) = P ∧ Monotone A ∧ ∀ p : ℕ, 0 < p → p ≤ k+1 →
          A p ⊆ P ∧ (A p).card = p*t ∧ (slopes (A p)).card = (2*p-1)*t ∧
          degree (p*t) ((2*p-1)*t) = Module.finrank ℚ K := by
  obtain ⟨N,hN⟩ := chains hk hε
  refine ⟨N,?_⟩
  intro P K _ hg ho hn hm hd
  rw [card_slopes] at hm
  obtain ⟨t,T,g,_,he,hf,_,_,_,ha,hl,hp⟩ := hN P K (no_three_iff.mp hg)
    (of_coordinates ho) hn (by simpa only [edge,Nat.cast_add,Nat.cast_one] using hm) hd
  refine ⟨t,chain T g t,he,hf,ha.symm,hl,?_⟩
  intro p h₁ h₂
  obtain ⟨hs,hc,hb,hd'⟩ := hp p h₁ h₂
  exact ⟨hs,hc,(card_slopes _).trans hb,hd'.degree_eq⟩

end Directions.BandGap.Lift.Drop
