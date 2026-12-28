module

public import Directions.NearMinimum.HullRigidity

/-!
# The closed seven-quarters range with sixteen thousand points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

variable {P V S : Finset ℂ} {p : ℂ} {n m : ℕ}

theorem narrow_seven {a : ℕ} (hn : 16000 ≤ n) (hm : 4*m ≤ 7*n) (ha : a ≤ n-2)
    (hu : 7*n/100 < a) (he : Second n m a) : 1024*n > 10000*(n-2-a) := by
  have hc : 10000*m ≤ 17502*n := by omega
  have hb : 10000*(2*m) ≤ 2*10000*n + 15000*n + 10000*6 := by omega
  have hd : 10000*(n-2-a) ≤ 9300*n := by omega
  by_contra! h
  by_cases h0 : 10000*(n-2-a) ≤ 1050*n
  · exact interval (L := 30) (E := 2) (F := 104) (u := 8948) (v := 15616)
        hn (by decide) ha hc hb he (J := 1024) (by omega) h0
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h1 : 10000*(n-2-a) ≤ 1129*n
  · exact interval (L := 30) (E := 2) (F := 104) (u := 8869) (v := 16396)
        hn (by decide) ha hc hb he (J := 1050) (by omega) h1
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h2 : 10000*(n-2-a) ≤ 1381*n
  · exact interval (L := 28) (E := 2) (F := 98) (u := 8617) (v := 16514)
        hn (by decide) ha hc hb he (J := 1129) (by omega) h2
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h3 : 10000*(n-2-a) ≤ 2254*n
  · exact interval (L := 23) (E := 2) (F := 82) (u := 7744) (v := 16681)
        hn (by decide) ha hc hb he (J := 1381) (by omega) h3
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h4 : 10000*(n-2-a) ≤ 4980*n
  · exact interval (L := 14) (E := 2) (F := 54) (u := 5018) (v := 16502)
        hn (by decide) ha hc hb he (J := 2254) (by omega) h4
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h5 : 10000*(n-2-a) ≤ 8311*n
  · exact interval (L := 7) (E := 2) (F := 32) (u := 1687) (v := 19828)
        hn (by decide) ha hc hb he (J := 4980) (by omega) h5
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h6 : 10000*(n-2-a) ≤ 9236*n
  · exact interval (L := 5) (E := 2) (F := 26) (u := 762) (v := 26529)
        hn (by decide) ha hc hb he (J := 8311) (by omega) h6
        (by decide) (by decide) (by decide) (by decide) (by decide)
  exact interval (L := 4) (E := 2) (F := 23) (u := 698) (v := 21921)
      hn (by decide) ha hc hb he (J := 9236) (by omega) hd
      (by decide) (by decide) (by decide) (by decide) (by decide)

namespace Polygon

variable (a : Polygon S)

include a in
theorem seven (hn : 16000 ≤ n) (hs : S.card = n-2) (hm : 4*(slopeSet S).card ≤ 7*n) :
    ∃ A ⊆ S, OnConic A ∧ 8976*n < 10000*(A.card+2) := by
  obtain ⟨q,hq,hu⟩ := a.start (u := 9998) (v := 24970) (L := 4) (M := 17502)
    (R := 700) (c := 7*n/100) hs (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by norm_num;omega)
  have he : Second n (slopeSet S).card (locus S q).card := by
    intro L
    simpa only [hs] using (a.second q L)
  have ht := narrow_seven hn hm (hs ▸ card_le_card (locus_subset S q)) hu he
  exact ⟨_,locus_subset S q,conic_locus hq,by omega⟩

end Polygon

theorem force_seven (hg : General P) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hc : V.card+1 = n) (hn : 16000 ≤ n) (hm : 4*(lines P).card ≤ 7*n) :
    EllipseOrCentre P := by
  obtain ⟨S,F,hS,he,hl,⟨a⟩⟩ := extract hg hs hv (by omega)
  obtain ⟨A,hA,ha,ht⟩ := a.seven hn (by omega) (by omega)
  let B := A.image F.symm
  have hb : B ⊆ P := by
    have := image_mono F.symm (hA.trans hS)
    rwa [image_affine_symm] at this
  have hj : B.card = A.card := card_image_of_injective _ F.symm.injective
  refine conic_rigid hg hb (by omega) (ha.image_affine F.symm) (by omega) ?_
  have hi : 718 ≤ 2*B.card-(lines P).card := by omega
  have hh := Nat.mul_le_mul_right (2*B.card-(lines P).card) hi
  rw [sq]
  omega

theorem centre_seven (hg : General P) (hi : SingleInterior P p) (hn : 16000 ≤ P.card)
    (hm : 4*(lines P).card ≤ 7*P.card) : CentredEllipse P p := by
  have he := force_seven hg (erase_subset p P) (by
    intro x hx
    exact (hi.vertex (mem_erase.mp hx).2 (mem_erase.mp hx).1).of_subset (erase_subset ..) hx)
    (by rw [card_erase_of_mem hi.1];omega) hn hm
  exact (he.nonvertex hi.1 hi.not_vertex).1

end Corners

end Directions
