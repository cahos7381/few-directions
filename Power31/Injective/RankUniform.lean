/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.RankProbes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

namespace Anchored

private theorem sandwich {r c : ℤ → ℝ} {C ε n : ℝ} {i : ℤ}
    (h : ∀ ⦃i k⦄, r i < r k → c i ≤ c k)
    (hp : ∀ z : ℝ, |z| ≤ (C+ε)*n → ∃ k, |r k-z| ≤ ε/4*n ∧ |c k-z| ≤ ε/4*n)
    (he : 0 < ε*n) (hi : |r i| ≤ C*n) :
    |r i-c i| ≤ ε*n := by
  obtain ⟨k,hk,hl⟩ := hp (r i+ε/2*n)
    (abs_le.mpr (by constructor <;> linarith only [abs_le.mp hi,he]))
  obtain ⟨l,hm,hn⟩ := hp (r i-ε/2*n)
    (abs_le.mpr (by constructor <;> linarith only [abs_le.mp hi,he]))
  exact abs_le.mpr ⟨by linarith only [abs_le.mp hl,he,h (i:=i) (k:=k) (by linarith only [abs_le.mp hk,he])],
    by linarith only [abs_le.mp hn,he,h (i:=l) (k:=i) (by linarith only [abs_le.mp hm,he])]⟩

/-- A uniform comparison over moving macroscopic space-time rectangles,
including all particles entering from beyond the initial rank window. -/
theorem uniform (h : Anchored x) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, |(j:ℝ)| ≤ C*n → ∀ i : ℤ,
      |((system B).rank x j i:ℝ)| ≤ C*n ∨ |current x j i| ≤ C*n →
      |((system B).rank x j i:ℝ)-current x j i| ≤ ε*n := by
  obtain ⟨N,hN⟩ := h.probes (C+ε) (show 0 < ε/4 by positivity)
  filter_upwards [hN,eventually_gt_atTop 0,(eventually_all_finset (Icc (-(N:ℤ)) N)).mpr
    (fun j _ => h.fixed j C he)] with n hn hw hs j hj i hi
  by_cases hsmall : j.natAbs < N
  · exact hs j (mem_Icc.mpr (by omega)) i hi
  have hε : 0 < ε*(n:ℝ) := by positivity
  specialize hn j (le_of_not_gt hsmall) (by linarith)
  let r : ℤ → ℝ := fun k => ((system B).rank x j k:ℝ)
  have hc : ∀ ⦃i k⦄, r i < r k → current x j i ≤ current x j k :=
    fun _ _ hi => h.ordered (Int.cast_lt.mp hi)
  rcases hi with hi|hi
  · exact sandwich hc hn hε hi
  have hd : ∀ ⦃i k⦄, current x j i < current x j k → r i ≤ r k :=
    fun _ _ hi => le_of_not_gt (fun hr => hi.not_ge (hc hr))
  rw [abs_sub_comm]
  exact sandwich hd (fun z hz => (hn z hz).imp fun k hk => hk.symm) hε hi

end Anchored
end Drawing
end Directions.BandGap.Lift.Rank.Wild
