/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Upper.CGTwoCopies

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! All affine maps of the second height share the same multiplicative excess. -/

namespace ComplexGap

namespace Two

open Fill

variable {S : Finset Chart} {q : ℂ} {n H : ℕ} {z : Chart} {A B : Finset ℂ}

def outputs (S : Finset Chart) (B : Finset ℂ) := S.biUnion fun z => B.image (act z)

def joint (S : Finset Chart) (B : Finset ℂ) := outputs S B \ B

def residual (S : Finset Chart) (B : Finset ℂ) (q : ℂ) :=
  outputs S B \ (B ∪ B.image (q*·))

theorem split (S : Finset Chart) (B : Finset ℂ) (q : ℂ) :
    (joint S B).card ≤ edge (q*·) B + (residual S B q).card := by
  have hs : joint S B ⊆ (B.image (q*·) \ B) ∪ residual S B q := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    by_cases h : y∈B.image (q*·)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hn⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hy,fun hu =>
      (mem_union.mp hu).elim hn h⟩)
  exact (card_le_card hs).trans (card_union_le _ _)

theorem Safe.residual_le (h : Safe S q n H B) (hq : q≠0) (hs : Left S q) :
    H * (residual S B q).card ≤ S.card * (2*B.card) := by
  apply Easy.excess_union S (fun z => B.image (act z)) _
  intro z hz
  have hn : z.1≠0 := (hs z hz).elim (fun e => by rw [e];exact one_ne_zero)
    (fun e => by rw [e];exact hq)
  have he (x : ℂ) : z.1 * act (shift z) x = act z x := by
    simp only [act,shift,one_mul,mul_add,mul_div_cancel₀ _ hn]
  have hu : B.image (act z) \ (B ∪ B.image (q*·)) ⊆
      (B.image (act (shift z)) \ B).image (z.1*·) := by
    intro y hy
    obtain ⟨hy,hm⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨_,mem_sdiff.mpr ⟨mem_image_of_mem _ hx,?_⟩,he x⟩
    intro hh
    apply hm
    rw [←he]
    rcases hs z hz with h | h
    · rw [h,one_mul]
      exact mem_union_left _ hh
    rw [h]
    exact mem_union_right _ (mem_image_of_mem _ hh)
  exact (Nat.mul_le_mul_left H ((card_le_card hu).trans card_image_le)).trans (h.2 z hz)

theorem add_points (S : Finset Chart) (hs : B⊆A) :
    (joint S A).card ≤ (joint S B).card + S.card*(A \ B).card := by
  have hu : joint S A ⊆ (joint S B) ∪ outputs S (A \ B) := by
    intro y hy
    obtain ⟨hy,hm⟩ := mem_sdiff.mp hy
    obtain ⟨z,hz,hy⟩ := mem_biUnion.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases h : x∈B
    · exact mem_union_left _ (mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ h⟩,fun h' => hm (hs h')⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨z,hz,mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,h⟩)⟩)
  have hv : (outputs S (A \ B)).card ≤ S.card*(A \ B).card :=
    card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le)
  exact ((card_le_card hu).trans (card_union_le _ _)).trans (Nat.add_le_add_left hv _)

end Two

end ComplexGap

end Directions.Critical
