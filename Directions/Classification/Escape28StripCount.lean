module

public import Directions.Classification.Escape28Layers

/-!
# Counting weak endpoints in packets with large quotas
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P T A : Finset ℂ} {q t B : ℝ} {L U K R b : ℕ} {x y d : ℂ}
variable {Z : ℂ → ℂ}

def joins (P T A : Finset ℂ) (Z : ℂ → ℂ) (B q t : ℝ) (k : ℤ) :=
  (cells P T Z B q t k).biUnion fun v =>
    (A ∩ cell P Z B t v) ×ˢ cell P Z B t v

theorem joins_bound (h : Strips P B q t) (hs : BandGap.Apart T (t/q^2))
    (ht : T ⊆ codes P) (hz : Supports T Z) (hn : ∀ d ∈ T, t/q^2 < dist d (code I))
    (hm : (codes P).card ≤ 2*P.card) (hu : Sparse P q U)
    (hr : 2 ≤ R) (hd : ∀ d ∈ T, b*L*R ≤ quota P q t d)
    (hR : 73728*b^2*L^2 ≤ R) (hU : 768*b^2*L^2*U ≤ P.card) (k : ℤ) :
    b*(joins P T (stable P q t L) Z B q t k).card ≤ 4*P.card^2 := by
  let V := cells P T Z B q t k
  let A := stable P q t L
  let X := cell P Z B t
  let m := fun v => (X v).card
  let w := fun v => (A ∩ X v).card
  let a := fun v : ℂ × ℤ => quota P q t v.1
  choose F hf using fun v => choose_reps P (X v) h.size.pos t L
  have hF := cell_family h hs hz hn hf k
  have hx : ∀ v ∈ V, (F v).card ≤ U := by
    rintro ⟨d,i⟩ hi
    have hd := (cells_iff.mp hi).1
    exact (card_le_card (hf (d,i)).sub).trans (slab_sparse h hu (hz _ hd).1 i)
  have hy : ∀ v ∈ V, m v ≤ 4*a v := by
    rintro ⟨d,i⟩ hi
    obtain ⟨hd,hi⟩ := cells_iff.mp hi
    obtain ⟨he,he'⟩ := hz _ hd
    have hmem : code (Z d) ∈ codes P := he'.symm ▸ ht hd
    have hh := slab_capacity h he hmem (layer_iff.mp hi).2
    rwa [he'] at hh
  have hp : ∀ v ∈ V, b*L*R ≤ a v := by
    rintro ⟨d,i⟩ hi
    exact hd _ (cells_iff.mp hi).1
  have hw : ∀ v ∈ V, w v ≤ L*(F v).card := fun v _ => (hf v).enough
  apply le_trans _ (hF.weak hr hx hy hw hp (cell_sum h hs hm Z k) hR hU)
  apply Nat.mul_le_mul_left
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro v _
  rw [card_product,mul_comm]

def front (P T A : Finset ℂ) (q t : ℝ) :=
  (A ×ˢ P) ∩ T.biUnion (packet P q t)

theorem front_sub (h : Strips P B q t) (hz : Supports T Z) (A : Finset ℂ) :
    front P T A q t ⊆ joins P T A Z B q t 0 ∪ joins P T A Z B q t 1 := by
  rintro ⟨x,y⟩ he
  obtain ⟨ha,hb⟩ := mem_inter.mp he
  obtain ⟨d,hd,hp⟩ := mem_biUnion.mp hb
  obtain ⟨hu,hc⟩ := hz d hd
  have hp' : (x,y) ∈ packet P q t (code (Z d)) := by rwa [hc]
  obtain ⟨i,hx,hy,hi⟩ := shared_slab h hu hp'
  have H : (x,y) ∈ joins P T A Z B q t (i%2) :=
    mem_biUnion.mpr ⟨(d,i),cells_iff.mpr ⟨hd,layer_iff.mpr ⟨rfl,hi⟩⟩,
      mem_product.mpr ⟨mem_inter.mpr ⟨(mem_product.mp ha).1,hx⟩,hy⟩⟩
  rcases (show i%2=0 ∨ i%2=1 by omega) with hi'|hi'
  · exact mem_union_left _ (hi' ▸ H)
  exact mem_union_right _ (hi' ▸ H)

theorem front_bound (h : Strips P B q t) (hs : BandGap.Apart T (t/q^2))
    (ht : T ⊆ codes P) (hn : ∀ d ∈ T, t/q^2 < dist d (code I))
    (hm : (codes P).card ≤ 2*P.card) (hu : Sparse P q U)
    (hr : 2 ≤ R) (hd : ∀ d ∈ T, b*L*R ≤ quota P q t d)
    (hR : 73728*b^2*L^2 ≤ R) (hU : 768*b^2*L^2*U ≤ P.card) :
    b*(front P T (stable P q t L) q t).card ≤ 8*P.card^2 := by
  obtain ⟨Z,hz⟩ := representatives ht
  have hb := joins_bound h hs ht hz hn hm hu hr hd hR hU
  have hf := (card_le_card (front_sub h hz (stable P q t L))).trans (card_union_le ..)
  linarith only [Nat.mul_le_mul_left b hf,hb 0,hb 1]

end Directions.BandGap.Escape28
