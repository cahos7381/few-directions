module

public import Directions.Reduction.UngarReach

/-!
# The middle windows are disjoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ungar

open scoped Classical
open Wiring Grid
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d : ℝ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

theorem sep.pack (hp : sep P) (hh : P.card = 2*h) (hn : ¬Collinear ℝ (P : Set ℂ)) :
    2*(∑ i∈range (slopeSet P).card, amount P h i) ≤ (slopeSet P).card := by
  let m := (slopeSet P).card
  let W := fun i => window m i (amount P h i)
  have hc (i : ℕ) : (W i).card = 2*amount P h i := window_size i (hp.cap hh hn i)
  have hs (i : ℕ) (hi : i∈range m) : W i ⊆ range m := by
    intro s hs
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs
    exact mem_range.mpr (Nat.mod_lt _ (Nat.zero_le i |>.trans_lt (mem_range.mp hi)))
  have hk (i : ℕ) : amount P h i ≤ m := by
    have := hp.cap hh hn i
    unfold m
    omega
  have hd : (↑(range m) : Set ℕ).PairwiseDisjoint W := by
    intro i hi j hj hne
    refine disjoint_left.mpr (fun s hs hs' => ?_)
    obtain ⟨l,hl⟩ := hp.reach hh (mem_range.mp hi) le_rfl (hk i) hs
    obtain ⟨k',hk'⟩ := hp.reach hh (mem_range.mp hj) le_rfl (hk j) hs'
    exact hne (hl.unique hk' (hp.board s) hh)
  have ht := card_le_card (biUnion_subset.mpr hs)
  rw [card_biUnion hd,card_range] at ht
  simp_rw [hc,←mul_sum] at ht
  exact ht

theorem sep.cover (hp : sep P) (hh : P.card = 2*h) :
    h ≤ ∑ i∈range (slopeSet P).card, amount P h i := by
  let m := (slopeSet P).card
  let U := fun i => up P h (slot P i) (slot P (i+1))
  have hs : bottom P h (slot P 0) ⊆ (range m).biUnion U := by
    intro x hx
    obtain ⟨hx,hlo⟩ := mem_filter.mp hx
    by_contra he
    have aux (i : ℕ) (hi : i ≤ m) : slot P i x < h := by
      induction i with
      | zero => exact hlo
      | succ i ih =>
        by_contra! hhi
        exact he (mem_biUnion.mpr ⟨i,mem_range.mpr hi,
          up_iff.mpr ⟨hx,ih (by omega),hhi⟩⟩)
    have hz := aux m le_rfl
    unfold m at hz
    rw [hp.reverse hx,mirror] at hz
    omega
  have ht := (card_le_card hs).trans (card_biUnion_le ..)
  rw [(hp.board 0).bottom (by omega)] at ht
  exact ht

theorem sep.even (hp : sep P) (hh : P.card = 2*h) (hn : ¬Collinear ℝ (P : Set ℂ)) :
    P.card ≤ (codes P).card := by
  have hc : (slopeSet P).card ≤ (codes P).card := card_image_le
  have := hp.cover hh
  have := hp.pack hh hn
  omega

end Ungar

end Directions
