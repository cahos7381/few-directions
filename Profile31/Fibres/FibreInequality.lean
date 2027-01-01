/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreTriangle

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! Finite lower bounds with separate translation and dilation costs. -/

open Real

variable {A : Finset ℂ} {q b : ℂ} {p e : ℕ}

theorem step_positive (ha : A.Nonempty) (ht : Step A p 1) : 0 < p := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy,_⟩ := endpoint hx (AddSubgroup.mem_zmultiples (1:ℂ)) one_ne_zero
  exact lt_of_lt_of_le (card_pos.mpr ⟨y,hy⟩) ht.2

theorem combined (ha : A.Nonempty) (hq : q≠0)
    (hd : Near A e (fun x => q*x+b)) (ht : Step A p 1) (he : 0<e)
    (hs : FreeTo q (2*⌊(A.card:ℝ)/e⌋₊+1)) :
    (A.card:ℝ) * (log ((A.card:ℝ)/p)-1) ≤ (e:ℝ) * (1+log (A.card:ℝ)) := by
  have hp := step_positive ha ht
  have h₀ := card_pos.mpr ha
  have hk : 0<(A.card:ℝ) := by positivity
  have he' : 0<(e:ℝ) := by positivity
  have hp' : 0<(p:ℝ) := by positivity
  have hh := log_nonneg (show 1≤(A.card:ℝ) by exact_mod_cast h₀)
  by_cases h : p≤A.card
  · have hu := triangle_bound hd hq (by intros;ring) ht hp h hs
    have hv : 0≤log ((A.card:ℝ)/p) := log_nonneg ((one_le_div hp').mpr (by exact_mod_cast h))
    have hl := triangular_cost hk he' _ hv (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _).le hu
    rwa [div_mul_eq_mul_div,div_le_iff₀ he',mul_comm (1+_)] at hl
  have hx := log_nonpos (by positivity : 0≤(A.card:ℝ)/p)
    ((div_le_one hp').mpr (by exact_mod_cast (le_of_not_ge h)))
  exact (mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith)).trans (by positivity)

theorem single_cost (ha : A.Nonempty) (hq : q≠0) (hd : Near A e (fun x => q*x+b))
    (ht : Step A e 1) (hs : FreeTo q (2*⌊(A.card:ℝ)/e⌋₊+1)) :
    (A.card:ℝ) * (log ((A.card:ℝ)/e)-1) ≤ (e:ℝ) * (1+log (A.card:ℝ)) :=
  combined ha hq hd ht (step_positive ha ht) hs

end Fibres

end ComplexGap

end Directions.Critical
