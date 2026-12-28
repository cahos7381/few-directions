module

public import Directions.Rigidity.Trace27EnergyBill

/-!
# Cost and budget on a single intercept
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}
variable {C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ} {f g : ℂ → ℝ}
variable {A : Set ℂ} {J X Y : Set ℝ} {r L : ℝ} {F : ℂ → ENNReal}

def spent (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    (f : ℂ → ℝ) (A : Set ℂ) (t : ℝ) :=
  charge μ o H s f (fun _ => 1) t + charge μ o H s f (mark A) t - charge μ o H s f f t

def budget (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s L r : ℝ)
    (S T : Set ℂ) (t : ℝ) :=
  r * mass (part μ o H s (mark (S ∪ T)) t) * L +
    (1/2)*(charge μ o H s (mark S) (mark S) t + charge μ o H s (mark T) (mark T) t)

theorem spent_accounts (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hd : AngularData μ s C 𝒜 R) (he : Corresponds μ C R (edgeAt μ o H s))
    (hf : Fraction μ f) (ha : MeasurableSet A) :
    Accounts (spent μ o H s f A) (cutCost (rowPair μ C R) f (fun _ => 1) (mark A)) :=
  ((charge_accounts hh hb hd he hf (one_fraction μ)).add
    (charge_accounts hh hb hd he hf (fraction_mark ha))).sub (charge_accounts hh hb hd he hf hf)

theorem budget_accounts (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hd : AngularData μ s C 𝒜 R) (he : Corresponds μ C R (edgeAt μ o H s))
    (hs : MeasurableSet S) (ht : MeasurableSet T) (hl : S ∪ T ⊆ eligible μ o H s)
    (L r : ℝ) :
    Accounts (budget μ o H s L r S T) (cutBudget μ (rowPair μ C R) L r S T) :=
  (((mass_accounts hh hb (hs.union ht) hl).scale r).scaleRight L).add
    (((charge_accounts hh hb hd he (fraction_mark hs) (fraction_mark hs)).add
      (charge_accounts hh hb hd he (fraction_mark ht) (fraction_mark ht))).scale (1/2))

theorem spent_nonneg (h : part μ o H s f t ≤ part μ o H s (mark A) t)
    (hh : InBox (part μ o H s (mark A) t) H)
    [IsFiniteMeasure (part μ o H s (mark A) t)] : 0 ≤ spent μ o H s f A t := by
  have := isFiniteMeasure_of_le _ h
  rw [spent,charge,charge,charge,add_sub_assoc,← energy_difference (hh.mono h) hh h]
  exact add_nonneg (energy_nonneg _ _) (energy_nonneg _ _)

theorem budget_outside (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s L r : ℝ)
    (ht : t ∉ J) (X Y : Set ℝ) :
    budget μ o H s L r (stencil o s J X) (stencil o s J Y) t = 0 := by
  rw [budget,part_union_outside μ o H s ht,charge,charge,
    part_outside μ o H s ht,part_outside μ o H s ht]
  simp [mass,energy]

theorem pass_zero (L : ℝ) (γ p n : Measure ℝ) : PassAt L γ p n 0 := by
  refine ⟨0,bot_le,by simp [mass],?_⟩
  have h := add_nonneg (energy_nonneg p p) (energy_nonneg n n)
  simpa [energy] using div_nonneg h (by norm_num : (0 : ℝ) ≤ 2)

end LayerBridge

end Trace
end Directions
