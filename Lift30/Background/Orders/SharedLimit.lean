module

public import Lift30.Background.Orders.SharedLayers
public import Directions.Conic.DuoCommon

/-!
# Reaching the small product regime with one fewer than the maximum number of exceptions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third

variable {A B P Q I S V : Finset ℂ} {u v : ℂ} {D n h : ℕ} {f : ℂ → Prop}

theorem Core.tight (h : Core P Q A B D) (hd : 0 < D)
    (hi : I ⊆ ((P ∪ Q) \ (A ∪ B)).erase 0) (hu : Set.InjOn symmetry ↑I)
    (hc : I.card ≤ D) :
    11*(crossCodes A B).card + 16*I.card*min A.card B.card ≤ 16*(crossCodes P Q).card := by
  let F := fun p => (opposite P A B p).image (fan p)
  let z := (crossCodes A B).card
  have hs (p) : opposite P A B p ⊆ A ∪ B := by
    unfold opposite
    split
    · exact subset_union_right
    exact subset_union_left
  have hf (p) : F p ⊆ (A ∪ B).image (fan p) := image_mono _ (hs p)
  have ht (p) (hp : p ∈ I) : (old (A ∪ B) p).card ≤ z/(8*D) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact h.chords p (hi hp)
  have ha (p) (hp : p ∈ I) : min A.card B.card ≤ (F p).card+z/(8*D) := by
    have hn : p ∉ opposite P A B p := fun hh =>
      (mem_sdiff.mp (mem_erase.mp (hi hp)).2).2 (hs _ hh)
    have hm : min A.card B.card ≤ (opposite P A B p).card := by
      unfold opposite
      split <;> omega
    apply (hm.trans (fan_loss (h.general.mono (hs _)) hn)).trans
    exact Nat.add_le_add (le_refl _) ((card_le_card (inter_subset_inter (hf p)
      (codes_mono (hs p)))).trans (ht p hp))
  have hz (p) (hp : p ∈ I) : (F p ∩ crossCodes A B).card ≤ z/(8*D) :=
    (card_le_card (inter_subset_inter (hf _) (to_codes ..))).trans (ht p hp)
  have hr (p) (hp : p ∈ I) (q) (hq : q ∈ I) (hn : p ≠ q) :
      (F p ∩ F q).card ≤ z/(8*D^2) := by
    refine (card_le_card (inter_subset_inter (hf p) (hf q))).trans ?_
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact h.pairs p (hi hp) q (hi hq) (fun he => hn (hu hp hq he))
  have hsub : crossCodes A B ∪ I.biUnion F ⊆ crossCodes P Q := by
    refine union_subset (part h.left h.right) ?_
    intro d hh
    obtain ⟨p,hp,hh⟩ := mem_biUnion.mp hh
    exact available h.left h.right (mem_erase.mp (hi hp)).2 hh
  have h₁ := union_bound _ _ ha hz hr
  have h₂ := tight_loss (z := z) hc
  unfold z at h₁ h₂
  linarith only [h₁,h₂,card_le_card hsub]


theorem roomy (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n) : 100000*D^2 ≤ n := by
  have h₁ := Nat.pow_le_pow_right (show 0 < 8*D^2 by positivity) (by decide : 1 ≤ 7)
  rw [pow_one] at h₁
  omega

structure Near (P Q A B : Finset ℂ) (n D : ℕ) (f : ℂ → Prop) : Prop where
  two : 2 ≤ D
  big : 9000000*(8*D^2)^7 ≤ n
  size : P.card = n
  size' : Q.card = n
  limit : (crossCodes P Q).card ≤ D*n
  main : Principal (P ∪ Q) (A ∪ B) f D
  near : (A ∪ B).card + 2*(D-1) ≤ (P ∪ Q).card
  trace : A = P ∩ (A ∪ B)
  trace' : B = Q ∩ (A ∪ B)

theorem Near.sizes (a : Near P Q A B n D f) :
    n ≤ A.card+(2*D-1) ∧ n ≤ B.card+(2*D-1) := by
  have hc := a.main.bound
  have ht := card_sdiff_add_card_eq_card a.main.sub
  have h₁ := card_le_card (sdiff_subset_sdiff (show P ⊆ P ∪ Q from subset_union_left)
    (Subset.refl (A ∪ B)))
  have h₂ := card_le_card (sdiff_subset_sdiff (show Q ⊆ P ∪ Q from subset_union_right)
    (Subset.refl (A ∪ B)))
  have h₃ := card_sdiff_add_card_inter P (A ∪ B)
  have h₄ := card_sdiff_add_card_inter Q (A ∪ B)
  have := a.two
  rw [← a.trace] at h₃
  rw [← a.trace'] at h₄
  have := a.size
  have := a.size'
  omega

theorem Near.thin (a : Near P Q A B n D f) : Thin A B := by
  have hn := roomy a.two a.big
  have hd := a.two
  have hD : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have h₁ := a.sizes.1
  have h₂ := a.sizes.2
  have hl : A ⊆ P := a.trace.subset.trans inter_subset_left
  have hr : B ⊆ Q := a.trace'.subset.trans inter_subset_left
  have g := supply hd a.big a.limit hl hr (by omega) (by omega)
    a.main.standard a.main.onCurve a.main.offCurve
  obtain ⟨I,hI,hi,hc⟩ := representatives _ (a.main.almost_full a.near).ge
  have hh := g.tight (by omega) hI hi (by omega)
  have hp : n ≤ min A.card B.card + 2*D := by omega
  have h₃ : I.card + 1 = D := by omega
  have ht : 11*(crossCodes A B).card ≤ 16*(min A.card B.card)+32*D^2 := by
    linarith only [hh,Nat.mul_le_mul_left D hp,a.limit,congrArg (· * min A.card B.card) h₃]
  exact ⟨by omega,by omega,by omega⟩

theorem Near.swap (a : Near P Q A B n D f) : Near Q P B A n D f := by
  refine ⟨a.two,a.big,a.size',a.size,by rw [Duo.swap];exact a.limit,?_,?_,?_,?_⟩
  · rw [union_comm Q P,union_comm B A];exact a.main
  · rw [union_comm Q P,union_comm B A];exact a.near
  · rw [union_comm B A];exact a.trace'
  rw [union_comm B A];exact a.trace

theorem Near.ellipse (a : Near P Q A B n D f) : f = (fun z => ‖z‖ = 1) :=
  a.thin.circle_only a.main.standard a.main.onCurve

theorem Near.fan_shape (a : Near P Q A B n D f) : ∃ h u v, Layers A B h u v := by
  apply a.thin.layers
  simpa only [a.ellipse] using a.main.onCurve

theorem find_near (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hm : (crossCodes P Q).card ≤ D*n)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hl : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7)
    (he : ∀ T ⊆ P ∪ Q, OnConic T → T.card+2*(D-1) ≤ (P ∪ Q).card) :
    ∃ (F : PlaneMap) (A B : Finset ℂ), Near (P.image F) (Q.image F) A B n D (fun z => ‖z‖ = 1) := by
  obtain ⟨F,f,S,g⟩ := joint hd hn hp hq hm hs hv hl
  have hsub := image_mono F.symm g.sub
  rw [image_affine_symm] at hsub
  have hc := he _ hsub (g.conic.image_affine F.symm)
  rw [card_image_of_injective _ F.symm.injective,←card_image_of_injective (P ∪ Q) F.injective,
    image_union] at hc
  rw [image_union] at g
  let A := P.image F ∩ S
  let B := Q.image F ∩ S
  have h : A ∪ B = S := by
    unfold A B
    rw [←union_inter_distrib_right,inter_eq_right.mpr g.sub]
  have a : Near (P.image F) (Q.image F) A B n D f :=
    ⟨hd,hn,by rwa [card_image_of_injective _ F.injective],
      by rwa [card_image_of_injective _ F.injective],by rwa [affine_cross],
      by rw [h];exact g,by rw [h];exact hc,by rw [h],by rw [h]⟩
  rw [a.ellipse] at a
  exact ⟨F,A,B,a⟩

end Duo

end Directions
