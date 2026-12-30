module

public import Lift30.Background.Structure.StableLayer
public import Lift30.Background.Orders.Torsion

/-!
# A second union estimate with absolute errors
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Chord

variable {P A B U I : Finset ℂ} {h : ℕ} {p q : ℂ}

def outside (h : ℕ) (A : Finset ℂ) (p : ℂ) := A.image (fan p) \ layer h (-1)

theorem outside_lower (hh : 0 < h) (ha : A ⊆ roots h)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) : A.card ≤ (outside h A p).card+18 := by
  let B := (roots h).filter fun x => partner p x ∈ roots h
  let S := A \ B
  have hb : B.card ≤ 18 := Polar.all_bound hh hp ho
  have hs (x) (hx : x ∈ S) : fan p x ∉ layer h (-1) := by
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact fun e => hx' (mem_filter.mpr ⟨ha hx,partner_mem hh (ha hx) e⟩)
  have hu (x) (hx : x ∈ S) : x ∈ roots h := ha (mem_sdiff.mp hx).1
  have hi : Set.InjOn (fan p) ↑S := by
    intro x hx y hy e
    by_contra hne
    apply hs x hx
    have h₁ := roots_unit hh (hu x hx)
    have h₂ := roots_unit hh (hu y hy)
    rw [fan_chord (p := p) (x := x) (y := y) (fun he => ho (he.symm ▸ h₁)) (fun he => ho (he.symm ▸ h₂)) hne e,
      code_chord h₂ h₁ (Ne.symm hne)]
    exact mem_image.mpr ⟨_,mul_mem_roots hh (hu y hy) (hu x hx),neg_one_mul _⟩
  have hm : S.image (fan p) ⊆ outside h A p := image_subset_iff.mpr fun x hx =>
    mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_sdiff.mp hx).1,hs x hx⟩
  have ht := card_le_card hm
  rw [card_image_of_injOn hi] at ht
  have hl : A.card ≤ S.card + B.card := by
    have hc := card_sdiff_add_card_inter A B
    have hu : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
    unfold S
    omega
  omega

/-- Successive losses of at most 18 at the polygon and 56 per pair. -/
theorem outside_budget (U I : Finset ℂ) (S : ℂ → Finset ℂ)
    (hh : 0 < h) (hu : U ⊆ layer h (-1))
    (ha : ∀ p ∈ I, S p ⊆ roots h)
    (hp : ∀ p ∈ I, p ≠ 0 ∧ ‖p‖ ≠ 1) (hi : Set.InjOn symmetry ↑I) :
    U.card + (∑ p ∈ I, (S p).card) + 10*I.card ≤
      (U ∪ I.biUnion (fun p => outside h (S p) p)).card + 28*I.card^2 := by
  let F := fun p => outside h (S p) p
  induction I using Finset.induction_on with
  | empty => simp
  | @insert p I hpi ih =>
    have hs := subset_insert p I
    have h₀ := ih (fun _ h => ha _ (hs h)) (fun _ h => hp _ (hs h))
      (hi.mono (coe_subset.mpr hs))
    have hpm := mem_insert_self p I
    obtain ⟨hne,ho⟩ := hp p hpm
    have hl : (F p ∩ I.biUnion F).card ≤ I.card*56 := by
      have hsub : F p ∩ I.biUnion F ⊆ I.biUnion (fun q => F p ∩ F q) := by
        intro x hx
        obtain ⟨hm,hx⟩ := mem_inter.mp hx
        obtain ⟨q,hq,hx⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨hm,hx⟩⟩
      apply (card_le_card hsub).trans
      apply card_biUnion_le_card_mul
      intro q hq
      obtain ⟨hq₀,hq'⟩ := hp q (hs hq)
      apply (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans
      exact direction_fan_finite hh (ha p hpm) (ha q (hs hq)) hne ho hq₀ hq'
        (fun e => hpi ((hi hpm (hs hq) e).symm ▸ hq))
    have hd : Disjoint (F p) U := disjoint_left.mpr (fun _ hx he => (mem_sdiff.mp hx).2 (hu he))
    have hx := card_union_add_card_inter (F p) (U ∪ I.biUnion F)
    rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hd,empty_union] at hx
    have hy : (S p).card ≤ (F p).card + 18 := outside_lower hh (ha p hpm) hne ho
    rw [sum_insert hpi,card_insert_of_notMem hpi,biUnion_insert,union_left_comm]
    unfold F at *
    linarith only [h₀,hx,hy,hl]

end LinearBound

end Directions
