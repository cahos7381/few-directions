/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.DropComplete

/-!
# Trace field and simultaneous sharp deletion in the original coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Drop


open Arithmetic Arithmetic.Stair Literal Phase Corona Turn.Petals

/-- A single chart and the same field work for all the prefixes. The last
clause includes sharpness among configurations of at most this degree. -/
theorem sharp_deletion {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
      NoThreeCollinear P → (∀ z ∈ P, z.re ∈ K ∧ z.im ∈ K) → N ≤ P.card →
      ((slopes P).card:ℝ) ≤ (2-1/(k+1:ℝ))*P.card →
      height P.card (Module.finrank ℚ K) ≤ 1/(k:ℝ) - ε →
      ∃ (h : ℕ) (T : PlaneMap) (g : ℂ),
        7 ≤ h ∧ Even h ∧ P.card = (k+1)*h ∧ (slopes P).card = (2*k+1)*h ∧
        2*Module.finrank ℚ K = h.totient ∧ ‖g‖ = 1 ∧ Aperiodic g ∧
        (∀ w : ℂ, IsPrimitiveRoot w h →
          K = IntermediateField.adjoin ℚ ({2*w.re} : Set ℝ) ∧ g ∈ cyclo w) ∧
        P = chain T g h (k+1) ∧ Monotone (chain T g h) ∧
        ∀ p : ℕ, 0 < p → p ≤ k+1 →
          chain T g h p ⊆ P ∧ (chain T g h p).card = p*h ∧
          (slopes (chain T g h p)).card = (2*p-1)*h ∧
          (∀ z ∈ chain T g h p, z.re ∈ K ∧ z.im ∈ K) ∧
          degree (p*h) ((2*p-1)*h) = Module.finrank ℚ K ∧
          Minimum p h (Module.finrank ℚ K) := by
  obtain ⟨N,hN⟩ := full_minimum exclude hk hε
  refine ⟨max N 1,?_⟩
  intro P K _ hg hp hn hm hd
  have ho := of_coordinates hp
  rw [card_slopes] at hm
  obtain ⟨h,F,hf,hmin⟩ := hN P K (no_three_iff.mp hg) ho (by omega)
    (by simpa only [edge,Nat.cast_add,Nat.cast_one] using hm) hd
  obtain ⟨T,g,hu,ha,hw,he⟩ := hf.chain ho (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
  have hh := hf.large
  refine ⟨h,T,g,hh,hf.even,hf.size,?_,hf.degree,hu,ha,?_,he,chain_mono ..,?_⟩
  · rw [card_slopes,hf.directions,show 2*(k+1)-1 = 2*k+1 by omega]
  · exact fun w hw' => ⟨hf.trace_field ho (mem_image_of_mem F hx) hw', hw w hw'⟩
  intro p hp₁ hp₂
  have hs : chain T g h p ⊆ P := he ▸ chain_mono T g h hp₂
  have hi := hmin p hp₁ hp₂
  exact ⟨hs,chain_card T p (by omega) hu ha,
    (card_slopes _).trans (chain_count T hp₁ (by omega) hu ha),
    fun z hz => hp z (hs hz),hi.degree_eq,hi⟩

end Directions.BandGap.Lift.Drop
