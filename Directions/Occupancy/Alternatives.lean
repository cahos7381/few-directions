module

public import Directions.Occupancy.TwoExceptions
public import Directions.Occupancy.ParaSharp
public import Directions.Occupancy.HyperSharp

/-!
# Four alternatives up to and including twice as many directions as points

Under a positive convex fraction hypothesis we give necessary conditions for
m ≤ 2n, including restrictions on the number and location of exceptions.
The later exact classification imposes a gap of seven instead.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Grid

/-- All the points are on the unit circle, with its centre also permitted. -/
def DiscType (Q : Finset ℂ) : Prop := ∀ x ∈ Q, x = 0 ∨ ‖x‖ = 1

/-- The noncentral exceptional pair need not be fully present. -/
structure Outlying (Q : Finset ℂ) (p : ℂ) (h : ℕ) : Prop where
  pos : 0 < h
  regular : OneLayer (onCircle Q) h
  size : 2*h < 3*(onCircle Q).card
  mem : p ∈ Q
  nz : p ≠ 0
  off : ‖p‖ ≠ 1
  other : Q \ onCircle Q ⊆ {0,p,-p}

/-- Necessary alternatives after an invertible affine change of coordinates. -/
def Alternatives (Q : Finset ℂ) : Prop :=
  DiscType Q ∨ (∀ x ∈ Q, Par x) ∨ (∀ x ∈ Q, x = 0 ∨ Hyp x) ∨
    ∃ p h, Outlying Q p h

def conicLimit (C : ℕ) : ℕ := max (C * 10^30) (21 * exceptionBound C)

def chainLimit (C : ℕ) : ℕ := max (chainThreshold C) (conicLimit (coreCost C))

variable {C h : ℕ} {P A V Q : Finset ℂ} {p : ℂ}

/-- If the conic is not bounded, the only allowed exceptional point
is the origin of a rectangular hyperbola in standard coordinates. -/
theorem unbounded_alternatives (hc : 0 < C) (hn : conicLimit C ≤ P.card) (hg : General P)
    (hm : (lines P).card ≤ 2*P.card) (hs : A ⊆ P) (ha : P.card ≤ C*A.card) (F : PlaneMap)
    (he : (∀ x ∈ A, Par (F x)) ∨ (∀ x ∈ A, Hyp (F x))) :
    Alternatives (P.image F) := by
  classical
  obtain ⟨hn,hlim⟩ := max_le_iff.mp hn
  let Q := P.image F
  have hq : Q.card = P.card := card_image_of_injective _ F.injective
  have hle : (codes Q).card ≤ 2*Q.card := by
    rw [← card_lines,hq]
    unfold Q
    rwa [card_lines_affine]
  have hsize (R : ℂ → Prop) [DecidablePred R] (hR : ∀ x ∈ A, R (F x)) :
      Q.card ≤ C * (Q.filter R).card := by
    have hsub : A.image F ⊆ Q.filter R := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨mem_image_of_mem _ (hs hx), hR x hx⟩
    have := card_le_card hsub
    rw [card_image_of_injective _ F.injective] at this
    exact hq.le.trans (ha.trans (Nat.mul_le_mul_left _ this))
  have hl (B : Finset ℂ) (hsub : B ⊆ Q) (hb : (Q \ B).card ≤ exceptionBound C) :
      10*(codes Q).card ≤ 21*B.card := by
    have := card_sdiff_add_card_eq_card hsub
    omega
  rcases he with hp | hh
  · have hx := hsize Par hp
    have hu : ∀ x ∈ Q.filter Par, Par x := fun _ ht => (mem_filter.mp ht).2
    have hv : ∀ x ∈ Q \ Q.filter Par, ¬Par x :=
      fun _ ht h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, h⟩)
    have hlarge := Nat.le_of_mul_le_mul_left ((hn.trans_eq hq.symm).trans hx) hc
    have hb := parabola_exception_bound hc (filter_subset _ _) sdiff_subset hu hv
      (by omega) hx hle
    exact Or.inr (Or.inl fun x h => by
      by_contra hh
      exact SecondGrid.no_parabolic_exception (hg.image_affine F) (filter_subset ..) hu
        hlarge (hl _ (filter_subset ..) hb) h hh)
  · have hx := hsize Hyp hh
    have hu : ∀ x ∈ Q.filter Hyp, Hyp x := fun _ ht => (mem_filter.mp ht).2
    have hv : ∀ x ∈ Q \ Q.filter Hyp, ¬Hyp x :=
      fun _ ht h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, h⟩)
    have hlarge := Nat.le_of_mul_le_mul_left ((hn.trans_eq hq.symm).trans hx) hc
    have hb := hyperbola_exception_bound hc (filter_subset _ _) sdiff_subset hu hv
      (by omega) hx hle
    refine Or.inr (Or.inr (Or.inl fun x h => ?_))
    by_contra! h'
    exact SecondGrid.no_hyperbolic_exception (hg.image_affine F) (filter_subset ..) hu
      hlarge (hl _ (filter_subset ..) hb) h h'.2 h'.1

theorem alternatives_of_conic (hc : 0 < C) (hn : conicLimit C ≤ P.card) (hg : General P)
    (hm : (lines P).card ≤ 2*P.card) (hs : A ⊆ P) (he : OnConic A)
    (ha : P.card ≤ C*A.card) : ∃ F : PlaneMap, Alternatives (P.image F) := by
  obtain ⟨hn',hlim⟩ := max_le_iff.mp hn
  have hlarge := Nat.le_of_mul_le_mul_left (hn'.trans ha) hc
  rcases NormalConic.of_onConic (hg.mono hs) (by omega) he with hell | ⟨F, he⟩
  case inr => exact ⟨F,unbounded_alternatives hc hn hg hm hs ha F he⟩
  obtain ⟨F,hf⟩ := hell
  have hu : ∀ t ∈ A.image F, ‖t‖ = 1 := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact hf _ hx
  obtain ⟨G,_,hG,h1⟩ := normalize_circle hu
    (card_pos.mp (by rw [card_image_of_injective _ F.injective]; omega))
  let L := F.trans G
  let Q := P.image L
  have hq : Q.card = P.card := card_image_of_injective _ L.injective
  have hqg : General Q := hg.image_affine L
  have hx : A.image L ⊆ onCircle Q := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_image_of_mem L (hs hx),(hG (F x)).trans (hf _ hx)⟩
  have h1' : 1 ∈ onCircle Q := hx (by rw [image_image] at h1; exact h1)
  have hle := card_le_card hx
  rw [card_image_of_injective _ L.injective] at hle
  have hm' : (lines Q).card = (lines P).card := card_lines_affine L P
  have hcodes : (codes Q).card ≤ 2*Q.card := by rw [← card_lines,hm',hq]; omega
  have ha' := hq.le.trans (ha.trans (Nat.mul_le_mul_left _ hle))
  have hb := onCircle_large hc hqg (by omega) ha' hcodes
  refine ⟨L,?_⟩
  by_cases h : DiscType Q
  · exact Or.inl h
  unfold DiscType at h
  push Not at h
  obtain ⟨p,hp,hp0,hp'⟩ := h
  obtain ⟨k,hk,ha,hsize,ho⟩ := DoubleFan.only_two hqg h1' (by omega) (by omega) hp hp0 hp'
  exact Or.inr (Or.inr (Or.inr ⟨p,k,hk,ha,hsize,hp,hp0,hp',ho⟩))

theorem alternatives_chain (hc : 0 < C) (hn : chainLimit C ≤ P.card) (hg : General P)
    (hm : (lines P).card ≤ 2*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C * V.card) :
    ∃ F : PlaneMap, Alternatives (P.image F) := by
  obtain ⟨hn1,hn2⟩ := max_le_iff.mp hn
  obtain ⟨T, ht, he, hsize⟩ := conic_core_of_subset hc hn1 hg hm hs hv ha
  exact alternatives_of_conic (coreCost_pos hc) hn2 hg hm ht he hsize

theorem Outlying.size_zero (ho : Outlying Q p h) : Q.card ≤ (onCircle Q).card + 3 := by
  have hb := (card_le_card ho.other).trans (card_insert_le ..)
  have := card_le_two (a := p) (b := -p)
  have := card_sdiff_add_card_eq_card (show onCircle Q ⊆ Q from filter_subset ..)
  omega

theorem Outlying.size_nonzero (ho : Outlying Q p h) (hz : 0 ∉ Q) :
    Q.card ≤ (onCircle Q).card + 2 := by
  have hs : Q \ onCircle Q ⊆ {p,-p} := by
    intro q hq
    exact (mem_insert.mp (ho.other hq)).resolve_left (fun he => hz (he ▸ (mem_sdiff.mp hq).1))
  have := (card_le_card hs).trans card_le_two
  have := card_sdiff_add_card_eq_card (show onCircle Q ⊆ Q from filter_subset ..)
  omega

theorem Outlying.lower (ho : Outlying Q p h) (hg : General Q) :
    2*Q.card ≤ (lines Q).card + 6 := by
  rw [card_lines]
  have ht : onCircle Q ⊆ Q := filter_subset ..
  by_cases hz : 0 ∈ Q
  · have hi := insert_subset hz ht
    have hu := onCircle_unit Q
    have h := (ho.regular.large ho.pos ((hg.mono hi).antipodeFree hu) hu).trans
      (card_le_card (codes_mono hi))
    have := ho.size_zero
    omega
  have := one_layer_external hg ht ho.mem ho.off ho.pos ho.regular
  have := ho.size_nonzero hz
  omega

theorem hyperbola_centre_lower (hh : ∀ x ∈ Q, x = 0 ∨ Hyp x) :
    2*Q.card ≤ (lines Q).card + 6 := by
  rw [card_lines]
  have ht : ∀ x ∈ Q.erase 0, Hyp x :=
    fun x hx => (hh x (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
  have := hyper_lower ht
  have := card_le_card (codes_mono (erase_subset (0 : ℂ) Q))
  by_cases hz : 0 ∈ Q
  · have := card_erase_of_mem hz
    omega
  have := erase_eq_of_notMem hz
  have := congrArg Finset.card this
  omega

theorem Alternatives.seven (ha : Alternatives Q) (hg : General Q)
    (hm : (lines Q).card + 7 ≤ 2*Q.card) : DiscType Q := by
  rcases ha with hd | hp | hh | ⟨p,h,ho⟩
  · exact hd
  · rw [card_lines] at hm
    have := para_lower hp
    omega
  · have := hyperbola_centre_lower hh
    omega
  · have := ho.lower hg
    omega

theorem seven_of_alternatives (hg : General P) (hm : (lines P).card + 7 ≤ 2*P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) : EllipseOrCentre P := by
  obtain ⟨F,hF⟩ := ha
  have hd := hF.seven (hg.image_affine F) (by
    rw [card_lines_affine,card_image_of_injective _ F.injective]; exact hm)
  exact ⟨F,fun x hx => hd _ (mem_image_of_mem _ hx)⟩

theorem seven_of_convex_chain (hc : 0 < C) (hn : chainLimit C ≤ P.card)
    (hg : General P) (hm : (lines P).card + 7 ≤ 2*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C*V.card) :
    EllipseOrCentre P :=
  seven_of_alternatives hg hm (alternatives_chain hc hn hg (by omega) hs hv ha)

theorem seven_of_vertices_chain (hc : 0 < C) (hn : chainLimit C ≤ P.card)
    (hg : General P) (hm : (lines P).card + 7 ≤ 2*P.card)
    (hv : ∀ x ∈ V, Vertex P x) (ha : P.card ≤ C*V.card+1) :
    EllipseOrCentre P := by
  obtain ⟨hn1,hn2⟩ := max_le_iff.mp hn
  obtain ⟨T,ht,he,hsize⟩ := conic_core_of_chain hc hn1 (by omega) ha (extract_chain hg hv)
  exact seven_of_alternatives hg hm
    (alternatives_of_conic (coreCost_pos hc) hn2 hg (by omega) ht he hsize)

theorem single_seven_chain (hn : chainLimit 1 ≤ P.card) (hg : General P)
    (hi : SingleInterior P p) (hm : (lines P).card + 7 ≤ 2*P.card) :
    CentredEllipse P p := by
  have hv : ∀ x ∈ P.erase p, Vertex P x :=
    fun _ hx => hi.vertex (mem_erase.mp hx).2 (mem_erase.mp hx).1
  have ha : P.card ≤ 1 * (P.erase p).card + 1 := by rw [card_erase_of_mem hi.1]; omega
  exact ((seven_of_vertices_chain (by decide : 0 < 1) hn hg hm hv ha).nonvertex hi.1 hi.not_vertex).1

theorem seven_explicit_chain : chainLimit 1 ≤ 10^54 := by decide +kernel

end Directions
