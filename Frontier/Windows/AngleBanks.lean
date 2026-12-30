/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleCross

/-!
# Summing the cross-direction estimate over ordered banks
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
  {A₁ A₂ : ι → Finset ℂ} {G : ι → Finset ℝ} {D' : Finset ℝ}

def payments (F : ℂ → α) (X Y : Finset ℂ) (G : Finset ℝ) :=
  X.filter fun x => SingleChord X Y G ∧ ∃ y ∈ X, F y < F x

theorem payment_bound (hc : Rank.Projection.Clean X)
    (hc' : Rank.Projection.Clean Y) (h : Cross X Y D') (hf : Set.InjOn F ↑X) :
    min X.card Y.card ≤ 20000*D'.card+(payments F X Y D').card := by
  rcases h.bound hc hc' with h₁|h₁
  · exact h₁.trans (Nat.le_add_right ..)
  rcases X.eq_empty_or_nonempty with he|hne
  · simp [he]
  obtain ⟨u,hu,hm⟩ := exists_min_image X F hne
  have hs : X.erase u ⊆ payments F X Y D' := by
    intro p hp
    obtain ⟨h₁',h₂'⟩ := mem_erase.mp hp
    exact mem_filter.mpr ⟨h₂',h₁,u,hu,lt_of_le_of_ne (hm _ h₂')
      (fun heq => h₁' (hf h₂' hu heq.symm))⟩
  have ht := card_le_card hs
  rw [card_erase_of_mem hu] at ht
  obtain ⟨d,hd,_⟩ := h₁
  have hq := card_pos.mpr (show D'.Nonempty from ⟨d,hd⟩)
  omega

def Bank (F : ℂ → α) (P X : Finset ℂ) :=
  X ⊆ P ∧ ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ P, F x ≤ F z → F z ≤ F y → z ∈ X

theorem payments_disjoint (hp : Rank.Projection.Clean P)
    (ha : ∀ i ∈ J, Bank F P (A₁ i)) (hg : (J : Set ι).PairwiseDisjoint G) :
    (J : Set ι).PairwiseDisjoint (fun i => payments F (A₁ i) (A₂ i) (G i)) := by
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨hx,⟨r,hr,u,hu⟩,y,hy,hyx⟩ := mem_filter.mp hx
  obtain ⟨hx',⟨s,hs,v,hv⟩,z,hz,hzx⟩ := mem_filter.mp hx'
  have hm : ∃ w ∈ A₁ i, w ∈ A₁ j ∧ F w < F x := by
    rcases le_total (F y) (F z) with h|h
    · exact ⟨z,(ha _ hi).2 _ hy _ hx _ ((ha _ hj).1 hz) h hzx.le,hz,hzx⟩
    exact ⟨y,hy,(ha _ hj).2 _ hz _ hx' _ ((ha _ hi).1 hy) h hyx.le,hyx⟩
  obtain ⟨w,hw,hw',hwx⟩ := hm
  have hn := hp.re_ne ((ha _ hi).1 hw) ((ha _ hi).1 hx) (ne_of_apply_ne F hwx.ne)
  have hr' : slope w x = r := (chord_level hn).mpr
    ((hu _ (mem_union_left _ hw)).trans (hu _ (mem_union_left _ hx)).symm)
  have hs' : slope w x = s := (chord_level hn).mpr
    ((hv _ (mem_union_left _ hw')).trans (hv _ (mem_union_left _ hx')).symm)
  exact disjoint_left.mp (hg hi hj hne) hr ((hr'.symm.trans hs').symm ▸ hs)

theorem bank_sum (hp : Rank.Projection.Clean P) (hf : Set.InjOn F ↑P)
    (ha : ∀ i ∈ J, Bank F P (A₁ i)) (hb : ∀ i ∈ J, Rank.Projection.Clean (A₂ i))
    (hg : (J : Set ι).PairwiseDisjoint G) (hd : ∀ i ∈ J, G i ⊆ D')
    (hh : ∀ i ∈ J, Cross (A₁ i) (A₂ i) (G i)) :
    ∑ i ∈ J, min (A₁ i).card (A₂ i).card ≤ 20000*D'.card+P.card := by
  let U := fun i => payments F (A₁ i) (A₂ i) (G i)
  have hU : J.biUnion U ⊆ P := biUnion_subset.mpr fun i hi =>
    (filter_subset ..).trans (ha i hi).1
  have hs : (J : Set ι).PairwiseDisjoint U := payments_disjoint hp ha hg
  have ht : ∀ i ∈ J, min (A₁ i).card (A₂ i).card ≤ 20000*(G i).card+(U i).card := by
    intro i hi
    exact payment_bound ⟨hp.sep.mono (coe_subset.mpr (ha i hi).1)⟩
      (hb i hi) (hh i hi) (hf.mono (coe_subset.mpr (ha i hi).1))
  apply (sum_le_sum ht).trans
  rw [sum_add_distrib,←mul_sum,←card_biUnion hs,←card_biUnion hg]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card (biUnion_subset.mpr hd))) (card_le_card hU)

end Directions.BandGap.Lift.Angles
