module

public import Directions.Occupancy.FullOverlap
public import Directions.Occupancy.Core
public import Directions.Occupancy.NormalForm

/-!
# A corrected 2n minus a constant theorem

For point sets with a fixed positive proportion in convex position, a
constant saving from 2n directions forces an ellipse together with its
optional centre. The condition is on a subset, not necessarily hull vertices.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Grid

/-- The only allowed exception to containment in the ellipse is its centre. -/
def EllipseOrCentre (P : Finset ℂ) : Prop :=
  ∃ F : PlaneMap, ∀ x ∈ P, F x = 0 ∨ ‖F x‖ = 1

variable {P V A : Finset ℂ} {p q : ℂ} {C : ℕ}

theorem wide_exclude_unbounded (hc : 0 < C) (hn : C * 10 ^ 13 ≤ P.card)
    (hm : (lines P).card + (2 * exceptionBound C + 5) ≤ 2 * P.card) (hs : A ⊆ P)
    (ha : P.card ≤ C * A.card) (F : PlaneMap)
    (he : (∀ x ∈ A, Par (F x)) ∨ (∀ x ∈ A, Hyp (F x))) : False := by
  classical
  let Q := P.image F
  have hq : Q.card = P.card := card_image_of_injective _ F.injective
  have hm' : (codes Q).card + (2 * exceptionBound C + 5) ≤ 2 * Q.card := by
    rw [← card_lines, hq]
    unfold Q
    rwa [card_lines_affine]
  have hle : (codes Q).card ≤ 2 * Q.card := by omega
  have hcon (A : Finset ℂ) (hsub : A ⊆ Q) (hb : (Q \ A).card ≤ exceptionBound C)
      (hd : 2 * A.card ≤ (codes A).card + 4) : False := by
    have := card_le_card (codes_mono hsub)
    rw [card_sdiff_of_subset hsub] at hb
    omega
  have hsize (R : ℂ → Prop) [DecidablePred R] (hR : ∀ x ∈ A, R (F x)) :
      Q.card ≤ C * (Q.filter R).card := by
    have hsub : A.image F ⊆ Q.filter R := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨mem_image_of_mem _ (hs hx), hR x hx⟩
    have := card_le_card hsub
    rw [card_image_of_injective _ F.injective] at this
    exact hq.le.trans (ha.trans (Nat.mul_le_mul_left _ this))
  rcases he with hp | hh
  · have hx := hsize Par hp
    have hu : ∀ x ∈ Q.filter Par, Par x := fun _ ht => (mem_filter.mp ht).2
    have hv : ∀ x ∈ Q \ Q.filter Par, ¬Par x :=
      fun _ ht h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, h⟩)
    have := Nat.le_of_mul_le_mul_left ((hn.trans_eq hq.symm).trans hx) hc
    have hb := parabola_exception_bound hc (filter_subset _ _) sdiff_subset hu hv
      (by omega) hx hle
    exact hcon _ (filter_subset _ _) hb
      ((para_lower hu).trans (by omega))
  · have hx := hsize Hyp hh
    have hu : ∀ x ∈ Q.filter Hyp, Hyp x := fun _ ht => (mem_filter.mp ht).2
    have hv : ∀ x ∈ Q \ Q.filter Hyp, ¬Hyp x :=
      fun _ ht h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, h⟩)
    have := Nat.le_of_mul_le_mul_left ((hn.trans_eq hq.symm).trans hx) hc
    have hb := hyperbola_exception_bound hc (filter_subset _ _) sdiff_subset hu hv
      (by omega) hx hle
    exact hcon _ (filter_subset _ _) hb (hyper_lower hu)

/-- From a large subset on a conic to the entire configuration on an ellipse
and possibly its centre. The saving in the number of directions is constant. -/
theorem near_two_of_conic (hc : 0 < C) (hn : C * 10 ^ 13 ≤ P.card)
    (hg : General P) (hm : (lines P).card + (2 * exceptionBound C + 5) ≤ 2 * P.card)
    (hs : A ⊆ P) (he : OnConic A) (ha : P.card ≤ C * A.card) :
    EllipseOrCentre P := by
  have hlarge := Nat.le_of_mul_le_mul_left (hn.trans ha) hc
  have hell : OnEllipse A := by
    rcases NormalConic.of_onConic (hg.mono hs) (by omega) he with he | ⟨F, he⟩
    · exact he
    exact (wide_exclude_unbounded hc hn hm hs ha F he).elim
  obtain ⟨F, hf⟩ := hell
  have hu : ∀ t ∈ A.image F, ‖t‖ = 1 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    exact hf _ hx
  obtain ⟨G, _, hG, h1⟩ := normalize_circle hu
    (card_pos.mp (by rw [card_image_of_injective _ F.injective]; omega))
  let L := F.trans G
  let Q := P.image L
  have hq : Q.card = P.card := card_image_of_injective _ L.injective
  have hqg : General Q := hg.image_affine L
  have hx : A.image L ⊆ onCircle Q := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_image_of_mem L (hs hx), (hG (F x)).trans (hf _ hx)⟩
  have h1' : 1 ∈ onCircle Q := hx (by rw [image_image] at h1; exact h1)
  have hle := card_le_card hx
  rw [card_image_of_injective _ L.injective] at hle
  have hm' : (lines Q).card = (lines P).card := card_lines_affine L P
  have hcodes : (codes Q).card ≤ 2 * Q.card := by rw [← card_lines, hm', hq]; omega
  have ha' := hq.le.trans (ha.trans (Nat.mul_le_mul_left _ hle))
  have hb := onCircle_large hc hqg (by omega) ha' hcodes
  refine ⟨L, fun x hx => ?_⟩
  by_contra! hbad
  have hsingle := off_centre_sharp hqg (show onCircle Q ⊆ Q from filter_subset ..)
    (onCircle_unit Q) h1' (mem_image_of_mem L hx) hbad.1 hbad.2 (by omega)
  change 2 * (onCircle Q).card ≤ (lines Q).card + 2 at hsingle
  omega

def saving (C : ℕ) : ℕ := 2 * exceptionBound (coreCost C) + 5

def wideThreshold (C : ℕ) : ℕ := max (chainThreshold C) (coreCost C * 10 ^ 13)

/-- The condition on V is that it is in convex position on its own. -/
theorem near_two (hc : 0 < C) (hn : wideThreshold C ≤ P.card)
    (hg : General P) (hm : (lines P).card + saving C ≤ 2 * P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C * V.card) :
    EllipseOrCentre P := by
  obtain ⟨hn1, hn2⟩ := max_le_iff.mp hn
  obtain ⟨T, ht, he, hsize⟩ := conic_core_of_subset hc hn1 hg (by omega) hs hv ha
  exact near_two_of_conic (coreCost_pos hc) hn2 hg hm ht he hsize

theorem near_two_vertices (hc : 0 < C) (hn : wideThreshold C ≤ P.card)
    (hg : General P) (hm : (lines P).card + saving C ≤ 2 * P.card)
    (hv : ∀ x ∈ V, Vertex P x) (ha : P.card ≤ C * V.card) :
    EllipseOrCentre P := by
  obtain ⟨hn1, hn2⟩ := max_le_iff.mp hn
  obtain ⟨T, ht, he, hsize⟩ := conic_core hc hn1 hg (by omega) hv ha
  exact near_two_of_conic (coreCost_pos hc) hn2 hg hm ht he hsize

/-- Absorb the small order restriction into a single loss from twice the size. -/
def loss (C : ℕ) := saving C + 2 * wideThreshold C

theorem corrected_ellipse (hc : 0 < C) (hg : General P)
    (hm : (lines P).card + loss C ≤ 2 * P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C * V.card) :
    EllipseOrCentre P := by
  unfold loss at hm
  exact near_two hc (by omega) hg (by omega) hs hv ha

theorem EllipseOrCentre.cases (he : EllipseOrCentre P) :
    OnEllipse P ∨ ∃ p ∈ P, CentredEllipse P p := by
  obtain ⟨F, hf⟩ := he
  by_cases h : ∃ p ∈ P, F p = 0
  · obtain ⟨p, hp, h0⟩ := h
    exact Or.inr ⟨p, hp, F, h0, fun x hx hne =>
      (hf _ hx).resolve_left fun hz => hne (F.injective (hz.trans h0.symm))⟩
  push Not at h
  exact Or.inl ⟨F, fun x hx => (hf _ hx).resolve_left (h x hx)⟩

theorem EllipseOrCentre.nonvertex (he : EllipseOrCentre P)
    (hp : p ∈ P) (hn : ¬Vertex P p) :
    CentredEllipse P p ∧ ∀ q ∈ P, q ≠ p → Vertex P q := by
  obtain ⟨F, hf⟩ := he
  have hv (x : ℂ) (hx : x ∈ P) (hu : ‖F x‖ = 1) : Vertex P x := by
    rw [← vertex_iff F]
    apply extreme_of_unit _ (mem_image_of_mem _ hx) hu
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact (hf _ hz).elim (by intro he; rw [he]; simp) le_of_eq
  have h0 := (hf _ hp).resolve_right (fun hu => hn (hv _ hp hu))
  have hu (x : ℂ) (hx : x ∈ P) (hne : x ≠ p) : ‖F x‖ = 1 :=
    (hf _ hx).resolve_left (fun he => hne (F.injective (he.trans h0.symm)))
  exact ⟨⟨F, h0, hu⟩, fun x hx hn => hv _ hx (hu _ hx hn)⟩

/-- Two nonvertices force at least 2n - O_C(1) directions. -/
theorem two_nonvertices (hc : 0 < C) (hg : General P)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C * V.card)
    (hp : p ∈ P) (hq : q ∈ P) (hpv : ¬Vertex P p) (hqv : ¬Vertex P q) (hne : p ≠ q) :
    2 * P.card < (lines P).card + loss C := by
  by_contra! hm
  have he := corrected_ellipse hc hg hm hs hv ha
  exact hqv ((he.nonvertex hp hpv).2 q hq hne.symm)

theorem loss_two : loss 2 ≤ 10 ^ 61 := by decide +kernel

/-- Almost all the way up to twice the size there is only one possible
exception to the ellipse, and the interior point must be its centre. -/
theorem single_of_loss (hg : General P) (hi : SingleInterior P p)
    (hm : (lines P).card + loss 1 ≤ 2 * P.card) : CentredEllipse P p := by
  unfold loss at hm
  have hv : ∀ x ∈ P.erase p, Vertex P x :=
    fun _ hx => hi.vertex (mem_erase.mp hx).2 (mem_erase.mp hx).1
  have ha : P.card ≤ 1 * (P.erase p).card + 1 := by rw [card_erase_of_mem hi.1]; omega
  have hn : wideThreshold 1 ≤ P.card := by omega
  obtain ⟨hc, hs⟩ := max_le_iff.mp hn
  obtain ⟨T, ht, he, hsize⟩ := conic_core_of_chain (by decide : 0 < 1) hc (by omega)
    ha (extract_chain hg hv)
  have hE := near_two_of_conic (coreCost_pos (by decide : 0 < 1)) hs hg
    (show (lines P).card + saving 1 ≤ 2 * P.card by omega) ht he hsize
  exact (hE.nonvertex hi.1 hi.not_vertex).1

theorem loss_one : loss 1 ≤ 10 ^ 53 := by decide +kernel

theorem single_near_two (hg : General P) (hi : SingleInterior P p)
    (hm : (lines P).card + 10 ^ 53 ≤ 2 * P.card) : CentredEllipse P p := by
  have := loss_one
  exact single_of_loss hg hi (by omega)

end Directions
