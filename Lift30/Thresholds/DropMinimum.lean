/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropOptimal
/-!
# Simultaneous minimum degrees and exact direction counts after deletion
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Literal
variable {p k j t d : ℕ} {ε : ℝ}

/-- Sharp degree and sharp direction budget at p complete layers of t points each. -/
structure Minimum (p t d : ℕ) : Prop where
  degree_eq : degree (p*t) ((2*p-1)*t) = d
  field : IsLeast {e | HasBudget FieldCount (p*t) ((2*p-1)*t) e} d
  frame : IsLeast {e | HasBudget FrameCount (p*t) ((2*p-1)*t) e} d
  convex : IsLeast {e | HasBudget ConvexCount (p*t) ((2*p-1)*t) e} d
  ellipse : IsLeast {e | HasBudget EllipseCount (p*t) ((2*p-1)*t) e} d
  optimal : Stair.Optimal (p*t) ((2*p-1)*t) d
  unique : ∀ {u : ℕ}, Allowed (p*t) ((2*p-1)*t) u → u.totient ≤ 2*d → u=t
  exact_count : ∀ {P : Finset ℂ} {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K],
    General P → Over K P → P.card = p*t → Module.finrank ℚ K ≤ d →
    (lines P).card ≤ (2*p-1)*t → (lines P).card = (2*p-1)*t

theorem minima (h : Rank.Projection.Exclusion) (k : ℕ) :
    ∃ N : ℕ, ∀ t d : ℕ, N ≤ t → Narrow k ((k+1)*t) d → 2*d = t.totient →
      ∀ p : ℕ, 0 < p → p ≤ k+1 → Minimum p t d := by
  have hc := edge_less (by omega : 0 < k+1)
  obtain ⟨N,hN⟩ := h.minimum hc
  obtain ⟨M,hM⟩ := h.reduces hc
  refine ⟨max N M,?_⟩
  intro t d ht hn hd p hp hq
  have hb := edge_bound (t:=t) hp hq
  have hf := Nat.le_mul_of_pos_left t hp
  have hfit := Nat.mul_le_mul_right t (show p ≤ 2*p-1 by omega)
  obtain ⟨hl,hfr,hv,he,ho⟩ := hN _ _ (by omega) hfit hb
  have hd' := ho.eq (hn.optimal hd hp hq)
  rw [hd'] at hl hfr hv he ho
  refine ⟨hd',hl,hfr,hv,he,ho,fun hu hm => hn.unique hp hq hu hm,?_⟩
  intro P K hK hg hf' hs h₁ h₂
  exact hn.exact_count hp hq (hM _ _ (by omega) hb) hg hf' hs h₁ h₂

theorem full_minimum (h : Rank.Projection.Exclusion) (hk : 0 < k) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
      General P → Over K P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ edge (k+1)*P.card →
      height P.card (Module.finrank ℚ K) ≤ 1/(k:ℝ) - ε →
      ∃ t F, Full P K (k+1) t F ∧
        ∀ p : ℕ, 0 < p → p ≤ k+1 → Minimum p t (Module.finrank ℚ K) := by
  obtain ⟨N,hN⟩ := full h hk hε
  obtain ⟨M,hM⟩ := minima h k
  obtain ⟨L,hL⟩ := eventually_atTop.1 (narrow hk hε)
  refine ⟨max N (max ((k+1)*M) L),?_⟩
  intro P K hK hg hp hn hm hd
  obtain ⟨t,F,hf⟩ := hN P K hg hp (by omega) hm hd
  have hw := hL _ (by omega) _ hd
  rw [hf.size] at hw hn
  have ht : M ≤ t := Nat.le_of_mul_le_mul_left (by omega : (k+1)*M ≤ (k+1)*t) (by omega)
  exact ⟨t,F,hf,hM t _ ht hw hf.degree⟩

end Directions.BandGap.Lift.Drop
