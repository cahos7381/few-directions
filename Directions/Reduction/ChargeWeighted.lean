module

public import Directions.Reduction.ChargePartition
public import Directions.Reduction.ChargeReduction

/-!
# Optimal factor two from an opposed center at odd criticality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Charge

open Occupancy

variable {P V A B D C : Finset ℂ} {o a b c d e x y z u v : ℂ} {w M : ℂ → ℕ}

theorem centered (hn : ¬Collinear ℝ (V : Set ℂ)) (hm : capacity V w M)
    (ho : o∈V) (hp : opposed V o) :
    2*(∑ x∈V, w x) ≤ ∑ d∈codes V, M d := by
  obtain ⟨t,hs⟩ := exists_separates V
  have h₁ := cyclic_sum (two_spokes hn ho) (hs.chart_inj.mono (coe_subset.mpr (spokes_sub ho)))
    (fun _ hd _ he h => hs.arc_inside ho hp hm hd he h)
    (fun _ hd _ he h => hs.arc_outside ho hp hm hd he h)
  have h₂ := spoke_charge hn hm ho
  have h₃ := mass_total ho w
  have h₄ := sum_sdiff (f:=M) (spokes_sub ho)
  omega

theorem weighted
    (hc : ∀ S : Finset ℂ, ¬Collinear ℝ (S : Set ℂ) → (codes S).card + 1 = S.card →
      ∃ o∈S, ∀ x∈S, x ≠ o → ∃ y∈S, ∃ r : ℝ, r < 0 ∧ y-o = r • (x-o))
    (hn : ¬Collinear ℝ (V : Set ℂ)) (hm : capacity V w M) :
    2*(∑ x∈V, w x) ≤ ∑ d∈codes V, M d := by
  refine reduce_critical ?_ hn hm
  intro S hs hd w M h
  obtain ⟨o,ho,hp⟩ := hc S hs hd
  exact centered hs h ho hp

theorem clusters
    (hc : ∀ S : Finset ℂ, ¬Collinear ℝ (S : Set ℂ) → (codes S).card + 1 = S.card →
      ∃ o∈S, ∀ x∈S, x ≠ o → ∃ y∈S, ∃ r : ℝ, r < 0 ∧ y-o = r • (x-o))
    {F : ℂ → Finset ℂ} (hg : General P) (hn : ¬Collinear ℝ (V : Set ℂ))
    (hr : represents P V w F) (hd : (↑(codes V) : Set ℂ).PairwiseDisjoint F)
    (hs : ∀ d∈codes V, F d ⊆ codes P) :
    2*(∑ x∈V, w x) ≤ (lines P).card + (lines V).card :=
  (weighted hc hn (represented hg hr)).trans (total_range hd hs)

end Charge
end Directions
