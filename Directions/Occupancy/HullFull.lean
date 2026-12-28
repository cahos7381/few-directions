module

public import Directions.Occupancy.HullExtract
public import Directions.Occupancy.GridCircle
public import Directions.Occupancy.GridHyper
public import Directions.Occupancy.GridPara

/-!
The four geometric alternatives from a large convex subset at sixty thousand points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

variable {P V S A : Finset ℂ} {p : ℂ} {n m : ℕ}

theorem narrow_full {a : ℕ} (hn : 60000 ≤ n) (hm : m ≤ 2*n) (ha : a ≤ n-2)
    (hu : 21*n/500 < a) (he : Second n m a) : 798*n > 10000*(n-2-a) := by
  have hc : 10000*m ≤ 20001*n := by omega
  have hb : 10000*(2*m) ≤ 2*10000*n + 20000*n + 10000*6 := by omega
  have hd : 10000*(n-2-a) ≤ 9580*n := by omega
  by_contra! h
  by_cases h0 : 10000*(n-2-a) ≤ 818*n
  · exact interval (L := 51) (E := 1) (F := 46) (u := 9181) (v := 20652)
        hn (by decide) ha hc hb he (J := 798) (by omega) h0
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h1 : 10000*(n-2-a) ≤ 883*n
  · exact interval (L := 49) (E := 1) (F := 44) (u := 9116) (v := 20038)
        hn (by decide) ha hc hb he (J := 818) (by omega) h1
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h2 : 10000*(n-2-a) ≤ 1110*n
  · exact interval (L := 46) (E := 1) (F := 41) (u := 8889) (v := 20577)
        hn (by decide) ha hc hb he (J := 883) (by omega) h2
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h3 : 10000*(n-2-a) ≤ 2022*n
  · exact interval (L := 37) (E := 1) (F := 34) (u := 7977) (v := 21036)
        hn (by decide) ha hc hb he (J := 1110) (by omega) h3
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h4 : 10000*(n-2-a) ≤ 5379*n
  · exact interval (L := 21) (E := 1) (F := 21) (u := 4620) (v := 22441)
        hn (by decide) ha hc hb he (J := 2022) (by omega) h4
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h5 : 10000*(n-2-a) ≤ 8927*n
  · exact interval (L := 8) (E := 1) (F := 10) (u := 1072) (v := 23022)
        hn (by decide) ha hc hb he (J := 5379) (by omega) h5
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h6 : 10000*(n-2-a) ≤ 9535*n
  · exact interval (L := 5) (E := 1) (F := 7) (u := 464) (v := 24628)
        hn (by decide) ha hc hb he (J := 8927) (by omega) h6
        (by decide) (by decide) (by decide) (by decide) (by decide)
  exact interval (L := 5) (E := 1) (F := 7) (u := 419) (v := 27668)
      hn (by decide) ha hc hb he (J := 9535) (by omega) hd
      (by decide) (by decide) (by decide) (by decide) (by decide)

namespace Polygon

variable (a : Polygon S)

include a in
theorem full (hn : 60000 ≤ n) (hs : S.card = n-2) (hm : (slopeSet S).card ≤ 2*n) :
    ∃ A ⊆ S, OnConic A ∧ 9202*n < 10000*(A.card+2) := by
  obtain ⟨q,hq,hu⟩ := a.start (u := 9999) (v := 29992) (L := 5) (M := 20001)
    (R := 420) (c := 21*n/500) hs (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by norm_num;omega)
  have he : Second n (slopeSet S).card (locus S q).card := by
    intro L
    simpa only [hs] using (a.second q L)
  have ht := narrow_full hn hm (hs ▸ card_le_card (locus_subset S q)) hu he
  exact ⟨_,locus_subset S q,conic_locus hq,by omega⟩

end Polygon

open Grid

theorem alternatives_of_large_conic (hg : General P) (hs : A ⊆ P) (he : OnConic A)
    (ha : 55000 ≤ A.card) (hm : 1000*(lines P).card ≤ 2174*A.card) :
    ∃ F : PlaneMap, Alternatives (P.image F) := by
  rcases NormalConic.of_onConic (hg.mono hs) (by omega) he with hell | ⟨F, he⟩
  case inr =>
    have hl : 1000*(codes (P.image F)).card ≤ 2174*(A.image F).card := by
      rwa [card_codes_affine,←card_lines,card_image_of_injective _ F.injective]
    have hh : 55000 ≤ (A.image F).card := by rwa [card_image_of_injective _ F.injective]
    have ht := image_mono F hs
    rcases he with hp|hp
    · refine ⟨F,Or.inr (Or.inl fun x hx => ?_)⟩
      by_contra hc
      exact Strips.parabola (hg.image_affine F) ht (by
        intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        exact hp _ hz) hh hl hx hc
    refine ⟨F,Or.inr (Or.inr (Or.inl fun x hx => ?_))⟩
    by_contra! hc
    exact Strips.hyperbola (hg.image_affine F) ht (by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact hp _ hz) hh hl hx hc.2 hc.1
  obtain ⟨F,hf⟩ := hell
  have hu : ∀ t ∈ A.image F, ‖t‖ = 1 := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact hf _ hx
  obtain ⟨G,_,hG,h1⟩ := normalize_circle hu
    (card_pos.mp (by rw [card_image_of_injective _ F.injective]; omega))
  let L := F.trans G
  let Q := P.image L
  have hqg : General Q := hg.image_affine L
  have hx : A.image L ⊆ onCircle Q := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_image_of_mem L (hs hx),(hG (F x)).trans (hf _ hx)⟩
  have h1' : 1 ∈ onCircle Q := hx (by rw [image_image] at h1; exact h1)
  have hle := card_le_card hx
  rw [card_image_of_injective _ L.injective] at hle
  have hm' : (lines Q).card = (lines P).card := card_lines_affine L P
  have hcodes : (codes Q).card = (lines P).card := by rw [←card_lines,hm']
  refine ⟨L,?_⟩
  by_cases h : DiscType Q
  · exact Or.inl h
  unfold DiscType at h
  push Not at h
  obtain ⟨p,hp,hp0,hp'⟩ := h
  obtain ⟨k,hk,ha,hsize,ho⟩ := Strips.only_two hqg h1' (by omega) (by omega) hp hp0 hp'
  exact Or.inr (Or.inr (Or.inr ⟨p,k,hk,ha,hsize,hp,hp0,hp',ho⟩))

theorem full (hg : General P) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hc : V.card+1 = n) (hn : 60000 ≤ n) (hm : (lines P).card ≤ 2*n) :
    ∃ F : PlaneMap, Alternatives (P.image F) := by
  obtain ⟨S,F,hS,he,hl,⟨a⟩⟩ := extract hg hs hv (by omega)
  obtain ⟨A,hA,ha,ht⟩ := a.full hn (by omega) (by omega)
  let B := A.image F.symm
  have hb : B ⊆ P := by
    have := image_mono F.symm (hA.trans hS)
    rwa [image_affine_symm] at this
  have hj : B.card = A.card := card_image_of_injective _ F.symm.injective
  exact alternatives_of_large_conic hg hb (ha.image_affine F.symm) (by omega) (by omega)

theorem single_full (hg : General P) (hi : SingleInterior P p) (hn : 60000 ≤ P.card)
    (hm : (lines P).card ≤ 2*P.card) : ∃ F : PlaneMap, Alternatives (P.image F) :=
  full hg (erase_subset p P) (by
    intro x hx
    exact (hi.vertex (mem_erase.mp hx).2 (mem_erase.mp hx).1).of_subset (erase_subset ..) hx)
    (by rw [card_erase_of_mem hi.1];omega) hn hm

end Corners

end Directions
