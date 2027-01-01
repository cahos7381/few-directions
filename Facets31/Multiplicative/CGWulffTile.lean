/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Multiplicative.CGWulffSeed
public import Facets31.Cyclic.CGCyclicLevels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Every allowed multiplier shares the outer facet of the multiplicative simplex. -/

namespace ComplexGap

namespace Wulff

open scoped Topology

open Cyclic Two

variable {d n H M : ℕ} {q : Fin d → ℂˣ} {S : Finset Chart} {B U V : Finset ℂ}

def Allowed (S : Finset Chart) (q : Fin d → ℂˣ) :=
  ∀ g∈S,g.1=1 ∨ ∃ i,g.1=(q i:ℂ)

theorem tile_diff (U V B : Finset ℂ) (x : ℂ) :
    (tile V B x \ tile U B x).card ≤ (V \ U).card*B.card := by
  have hs : tile V B x \ tile U B x ⊆ tile (V \ U) B x := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    obtain ⟨u,hu,b,hb,rfl⟩ := mem_tile.mp hy
    exact mem_tile.mpr ⟨u,mem_sdiff.mpr ⟨hu,fun h => hn (mem_tile.mpr ⟨u,h,b,hb,rfl⟩)⟩,b,hb,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_product ..).le)

theorem inside (ha : Allowed S q) (hB : Inner S q n H B) (x : ℂ) :
    H*(outputs S (tile (levels q n) B x) \ tile (levels q (n+1)) B x).card ≤
      S.card*((levels q n).card*B.card) := by
  let U := levels q n
  let W := tile (levels q (n+1)) B x
  apply Easy.excess_union S (fun g => (tile U B x).image (act g)) W
  intro g hg
  let F := fun u => B.image (fun y => act g (u*(x+y)))
  have hs : (tile U B x).image (act g) ⊆ U.biUnion F := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    obtain ⟨u,hu,y,hy,rfl⟩ := mem_tile.mp hw
    exact mem_biUnion.mpr ⟨u,hu,mem_image_of_mem _ hy⟩
  apply (Nat.mul_le_mul_left _ (card_le_card (sdiff_subset_sdiff hs (Subset.refl W)))).trans
  apply Easy.excess_union U F W
  intro u hu
  have hv := step (ha g hg) hu
  have hn := nonzero hv
  have hsub : F u \ W ⊆
      (B.image (·+g.2/(g.1*u)) \ B).image (fun y => g.1*u*(x+y)) := by
    intro t ht
    obtain ⟨ht,hw⟩ := mem_sdiff.mp ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    have hact : g.1*u*(x+(y+g.2/(g.1*u)))=act g (u*(x+y)) := by
      rw [←add_assoc,mul_add,mul_div_cancel₀ _ hn,mul_assoc]
      rfl
    refine mem_image.mpr ⟨_,mem_sdiff.mpr ⟨mem_image_of_mem _ hy,?_⟩,hact⟩
    intro hh
    apply hw
    rw [←hact]
    exact mem_tile.mpr ⟨_,hv,_,hh,rfl⟩
  exact (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_image_le)).trans
    (hB g hg _ hv)

theorem safe (ha : Allowed S q) (hB : Inner S q n (M*n) B) (x : ℂ) :
    M*n*(joint S (tile (levels q n) B x)).card ≤
      (M*d+S.card)*((levels q n).card*B.card) := by
  let X := tile (levels q n) B x
  let Y := tile (levels q (n+1)) B x
  have hs : joint S X ⊆ (Y \ X) ∪ (outputs S X \ Y) := by
    intro y hy
    obtain ⟨hy,hN⟩ := mem_sdiff.mp hy
    by_cases h : y∈Y
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hN⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hy,h⟩)
  apply (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [mul_add,add_mul]
  apply Nat.add_le_add _ (inside ha hB x)
  apply (Nat.mul_le_mul_left _ (tile_diff _ _ _ _)).trans
  have h := Nat.mul_le_mul_left M (Nat.mul_le_mul_right B.card (boundary q n))
  simpa only [mul_assoc] using h

theorem joint_union (S : Finset Chart) (A B : Finset ℂ) :
    (joint S (A∪B)).card ≤ (joint S A).card+(joint S B).card := by
  have hs : joint S (A∪B) ⊆ joint S A ∪ joint S B := by
    intro y hy
    obtain ⟨hy,hN⟩ := mem_sdiff.mp hy
    obtain ⟨g,hg,hy⟩ := mem_biUnion.mp hy
    rw [image_union] at hy
    rcases mem_union.mp hy with h | h
    · exact mem_union_left _ (mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨g,hg,h⟩,fun h' => hN (mem_union_left _ h')⟩)
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨g,hg,h⟩,fun h' => hN (mem_union_right _ h')⟩)
  exact (card_le_card hs).trans (card_union_le ..)

theorem many (ha : Allowed S q) (hB : Inner S q n (M*n) B) (hz : 0∈B) (j : ℕ) :
    ∃ A : Finset ℂ, A.card=j*((levels q n).card*B.card) ∧
      M*n*(joint S A).card ≤ (M*d+S.card)*A.card := by
  induction j with
  | zero =>
    have hh : outputs S ∅=∅ := by ext x;simp [outputs]
    exact ⟨∅,by simp [joint,hh]⟩
  | succ j ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨x,hx,hc⟩ := fresh (fun _ h => nonzero (q:=q) (n:=n) h) hz A
    refine ⟨tile (levels q n) B x ∪ A,?_,?_⟩
    · rw [card_union_of_disjoint hx,hA,hc,Nat.succ_mul,add_comm]
    apply (Nat.mul_le_mul_left _ (joint_union ..)).trans
    rw [card_union_of_disjoint hx,hc,mul_add,mul_add]
    exact Nat.add_le_add (safe ha hB x) h

end Wulff

end ComplexGap

end Directions.Critical
