/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeMinimaxBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

open GrowthTypes
variable {b : Bool} {s t : ℕ} {C : ℝ} {u : ℕ → ℕ}

open RealModel
variable {U : Finset (ℝ × ℝ)}

variable {F : ℕ → Bool → Set ℕ}

theorem sup_choices (hd : 1≤d) (hs : 2≤s) (hh : d≤s)
    (hl : ∀ k b, possibleReal d s k b ⊆ F k b)
    (hu : ∀ k b, F k b ⊆ possible d s k b) (hk : 2≤k) (b : Bool) :
    sSup (F k b) ∈ F k b := by
  obtain ⟨U,hU,_⟩ := possible_fixed hd hs hh
  exact Nat.sSup_mem ⟨_,hl _ _ (hU _ _)⟩ ((possible_bdd d s hk b).mono (hu _ _))

theorem supremum_limit (hd : 1≤d) (hs : 2≤s) (hh : d≤s)
    (hl : ∀ k b, possibleReal d s k b ⊆ F k b)
    (hu : ∀ k b, F k b ⊆ possible d s k b) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => value d k (sSup (F k (mark k))))
      atTop (nhds (cost d (s-1))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨U,hU,hf⟩ := possible_fixed hd hs hh
    filter_upwards [eventually_ge_atTop 2,loglog_top.eventually (eventually_gt_atTop 0),
      (tendsto_order.mp (hf mark)).1 a ha] with k hk hℓ hv
    have hmem := hl k (mark k) (hU k (mark k))
    rw [Cartesian.least_eq] at hmem
    exact hv.trans_le (value_mono hℓ
      (le_csSup ((possible_bdd d s hk _).mono (hu _ _)) hmem) d)
  intro a ha
  filter_upwards [eventually_ge_atTop 2,possible_upper hd ha] with k hk hv
  exact hv _ _ (hu _ _ (sup_choices hd hs hh hl hu hk _))

/-- Maximum over arbitrary complex external templates, minimum over baselines. -/
theorem minimax (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => value d k (sSup (possible d s k (mark k))))
      atTop (nhds (cost d (s-1))) :=
  supremum_limit hd hs hh (possibleReal_sub d s) (fun _ _ => Set.Subset.rfl) mark

/-- The same coefficient with real slopes, a raised noncollinear template and
exactly d+1 distinct heights. -/
theorem minimax_real (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => value d k (sSup (possibleReal d s k (mark k))))
      atTop (nhds (cost d (s-1))) :=
  supremum_limit hd hs hh (fun _ _ => Set.Subset.rfl) (possibleReal_sub d s) mark


end Free

end Levels

end ComplexGap

end Directions.Critical
