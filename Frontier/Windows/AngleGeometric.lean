/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleAdjacency

/-!
# A geometric mean estimate summed over disjoint angular regions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {ι α : Type*} [LinearOrder α] {F : ℂ → α} {J : Finset ι}
  {A₁ A₂ : ι → Finset ℂ} {G : ι → Finset ℝ} {D' : Finset ℝ} {W : ι → ℕ}

/-- Two points on the smaller side suffice, with no cap hypothesis. -/
theorem Cross.geometric (h : Cross X Y D') (hc : Rank.Projection.Clean X)
    (hc' : Rank.Projection.Clean Y) (hf : Set.InjOn F ↑X)
    (hy : 2 ≤ Y.card) (hn : Y.card ≤ X.card) (hw : k^2 ≤ X.card*Y.card) :
    k ≤ 200000000000*D'.card+2*(adjacent F X D').card := by
  rcases h.power hc hc' hy hn with h₁|h₁
  · apply le_trans _ (Nat.le_add_right ..)
    have hh : k^2 ≤ (200000000000*D'.card)^2 := by
      rw [mul_pow]
      exact (hw.trans h₁).trans (Nat.mul_le_mul_right _ (by decide))
    exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hh
  obtain ⟨s,hs,r,_,hq⟩ := h₁
  have hu := adjacent_count hf (filter_subset (fun x => level s x = r) X)
    (D':=D') (by
      intro x hx y hy hxy
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      rwa [(chord_level (hc.re_ne hx hy hxy)).mpr (hx'.trans hy'.symm)])
  have hp := card_pos.mpr (show D'.Nonempty from ⟨s,hs⟩)
  have h₁ : k ≤ X.card := by
    apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) (Nat.zero_le _)
    rw [sq X.card]
    exact hw.trans (Nat.mul_le_mul_left _ hn)
  omega

theorem geometric_sum (hp : Rank.Projection.Clean P) (hf : Set.InjOn F ↑P)
    (ha : ∀ i ∈ J, Bank F P (A₁ i)) (hb : ∀ i ∈ J, Rank.Projection.Clean (A₂ i))
    (hg : (J : Set ι).PairwiseDisjoint G) (hd : ∀ i ∈ J, G i ⊆ D')
    (hh : ∀ i ∈ J, Cross (A₁ i) (A₂ i) (G i))
    (hs : ∀ i ∈ J, 2 ≤ (A₂ i).card ∧ (A₂ i).card ≤ (A₁ i).card)
    (hw : ∀ i ∈ J, (W i)^2 ≤ (A₁ i).card*(A₂ i).card) :
    ∑ i ∈ J, W i ≤ 200000000000*D'.card+2*P.card := by
  let U := fun i => adjacent F (A₁ i) (G i)
  have hU : J.biUnion U ⊆ P := biUnion_subset.mpr fun i hi =>
    (filter_subset ..).trans (ha i hi).1
  have hS : (J : Set ι).PairwiseDisjoint U := adjacent_disjoint hf ha hg
  have ht : ∀ i ∈ J, W i ≤ 200000000000*(G i).card+2*(U i).card := by
    intro i hi
    exact (hh i hi).geometric ⟨hp.sep.mono (coe_subset.mpr (ha i hi).1)⟩
      (hb i hi) (hf.mono (coe_subset.mpr (ha i hi).1)) (hs i hi).1 (hs i hi).2 (hw i hi)
  apply (sum_le_sum ht).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum,←card_biUnion hS,←card_biUnion hg]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card (biUnion_subset.mpr hd)))
    (Nat.mul_le_mul_left _ (card_le_card hU))

end Directions.BandGap.Lift.Angles
