/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitrarySuccessor
public import Lift30.Incidence.ElekesDense

/-!
# The line bound, positive density and a convex subset
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Literal LinearBound

variable {P V A : Finset ℂ} {D J L : ℕ}

/-- The cap here has no size hypothesis. -/
theorem ArbitraryChief.line_bound (ha : ArbitraryChief P D) (hd : 0 < D) :
    LineBound P (2*D+1) := by
  obtain ⟨X,hX,hg,_,hc,_⟩ := ha
  intro Y hY hy
  have h₀ := (LineBound.of_general hg) (Y ∩ X) inter_subset_right
    (hy.subset (coe_subset.mpr inter_subset_left))
  have h₁ := card_le_card (sdiff_subset_sdiff hY (Subset.refl X))
  have h₂ := card_sdiff_add_card_inter Y X
  have h₃ := card_sdiff_add_card_eq_card hX
  omega

theorem arbitrary_of_two_thirds (hd : 2 ≤ D) (hg : General A) (hs : A ⊆ P)
    (he : OnConic A) (hl : 2*P.card ≤ 3*A.card)
    (hn : 9000000*D^7 ≤ P.card) (hm : (lines P).card ≤ D*P.card) :
    ArbitraryChief P D := by
  obtain ⟨F,f,X,_,h⟩ := principal_of_two_thirds hg hs he hd hl hn hm
  refine ⟨X.image F.symm,?_,h.gen.image_affine F.symm,h.conic.image_affine F.symm,?_,?_⟩
  · have := image_mono F.symm h.sub
    rwa [image_affine_symm] at this
  · have h₀ := h.bound
    rw [card_image_of_injective _ F.injective] at h₀
    rw [card_image_of_injective _ F.symm.injective]
    omega
  intro U hu hU hc
  have := image_mono F.symm (h.dominates (image_mono F hu) (hU.image_affine F)
    (by rwa [card_image_of_injective _ F.injective]))
  rwa [image_affine_symm] at this

/-- Each vertex need only be extreme in the chosen subset. -/
def HasConvexSubset (D : ℕ) (P : Finset ℂ) : Prop :=
  ∃ V ⊆ P, (∀ x ∈ V, Vertex V x) ∧
    7*10^29*((D+1)/2)^9*P.card^5 ≤ V.card^7

theorem HasConvexSubset.chief (hv : HasConvexSubset D P) (hd : 2 ≤ D)
    (hn : 9000000*D^7 ≤ P.card) (hm : (lines P).card ≤ D*P.card) :
    ArbitraryChief P D := by
  obtain ⟨V,hs,hv,ht⟩ := hv
  obtain ⟨A,hA,hg,he,hc,hu⟩ := LinearBound.arbitrary hd hs hv hn hm ht
  exact ⟨A,hA,hg,he,by omega,hu⟩

theorem ArbitraryChief.convex_subset (ha : ArbitraryChief P D)
    (hn : 4*D+8 ≤ P.card) :
    ∃ V ⊆ P, (∀ x ∈ V, Vertex V x) ∧ P.card ≤ 2*V.card+(2*D-1) := by
  obtain ⟨A,hA,hg,he,hc,_⟩ := ha
  obtain ⟨V,hV,hv,ht⟩ := Views.half_conic hg (by omega) he
  exact ⟨V,hV.trans hA,ht,by omega⟩

/-- For fixed direction ratio, a bounded-collinearity subset of any fixed
positive density forces a uniform global line bound. The convex-subset
and principal-conic conditions describe precisely the same sets. -/
theorem line_convex_dense (D L J : ℕ) (hd : 2 ≤ D) (hl : 2 ≤ L) (hj : 2 ≤ J) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (slopes P).card ≤ D*P.card →
      (LineBound P (2*D+1) ↔ ArbitraryChief P D) ∧
      (LineBound P (2*D+1) ↔ HasConvexSubset D P) ∧
      (LineBound P (2*D+1) ↔ ∃ X ⊆ P, LineBound X L ∧ P.card ≤ J*X.card) := by
  obtain ⟨N,hN⟩ := bounded_chief D (2*D+1) hd
  obtain ⟨M,hM⟩ := bounded_dense D L J hd (by omega)
  let K := 7*10^29*((D+1)/2)^9*4^7
  refine ⟨N+M+K+9000000*D^7+4*D+8,?_⟩
  intro P hn hm
  rw [card_slopes] at hm
  have hp : 0 < D := by omega
  have h : LineBound P (2*D+1) ↔ ArbitraryChief P D :=
    ⟨fun hb => hN P hb (by omega) hm,fun ha => ha.line_bound hp⟩
  refine ⟨h,⟨?_,fun hv => (hv.chief hd (by omega) hm).line_bound hp⟩,⟨?_,?_⟩⟩
  · intro hb
    obtain ⟨V,hV,hv,ht⟩ := (h.mp hb).convex_subset (by omega)
    refine ⟨V,hV,hv,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^7 by decide)
    rw [←mul_assoc, mul_comm (4^7), ←mul_pow]
    refine le_trans (Nat.mul_le_mul_right _ (show K ≤ P.card by omega)) ?_
    rw [←pow_succ']
    have h₁ : P.card ≤ 4*V.card := by omega
    exact (Nat.pow_le_pow_right (show 0<P.card by omega) (by decide : 6≤7)).trans
      (Nat.pow_le_pow_left h₁ 7)
  · intro hb
    obtain ⟨A,hA,hg,_,hc,_⟩ := h.mp hb
    exact ⟨A,hA,(LineBound.of_general hg).weaken hl,
      le_trans (by omega : P.card ≤ 2*A.card) (Nat.mul_le_mul_right _ hj)⟩
  · rintro ⟨X,hX,hb,hc⟩
    exact (hM P (by omega) hm X hX hb hc).line_bound hp

theorem ArbitraryChief.wheel_iff (ha : ArbitraryChief P 2) (hn : 9000000*2^7 ≤ P.card)
    (hm : (slopes P).card+19+2*(P.card%2) ≤ 2*P.card+2) :
    ¬EllipseOrCentre P ↔ ∃ F : PlaneMap, Wheel.Canonical (P.image F) 5 := by
  rw [card_slopes] at hm
  constructor
  · intro he
    exact (ha.edge_iff (ha.line_bound (by decide)) hn).mp ⟨he,by
      have := ha.no_successor hn he hm
      unfold Wheel.threshold
      split_ifs <;> omega⟩
  rintro ⟨F,hc⟩
  exact hc.pullback.1

/-- Effective, with no restriction on collinearities in the ambient set. -/
theorem convex_wheel (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hn : 9000000*2^7 ≤ P.card) (ht : 7*10^29*P.card^5 ≤ V.card^7)
    (hm : (slopes P).card+19+2*(P.card%2) ≤ 2*P.card+2) :
    ¬EllipseOrCentre P ↔ ∃ F : PlaneMap, Wheel.Canonical (P.image F) 5 := by
  have h : HasConvexSubset 2 P := ⟨V,hs,hv,by simpa using ht⟩
  apply ArbitraryChief.wheel_iff _ hn hm
  rw [card_slopes] at hm
  exact h.chief le_rfl hn (by omega)

/-- A single positive-density subset suffices in place of a global cap. -/
theorem dense_wheel (L J : ℕ) (hj : 0 < J) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      (slopes P).card+19+2*(P.card%2) ≤ 2*P.card+2 →
      ∀ X ⊆ P, LineBound X L → P.card ≤ J*X.card →
        (¬EllipseOrCentre P ↔ ∃ F : PlaneMap, Wheel.Canonical (P.image F) 5) := by
  obtain ⟨N,hN⟩ := bounded_dense 2 L J le_rfl hj
  refine ⟨N+9000000*2^7,?_⟩
  intro P hn hm X hX hb hc
  apply ArbitraryChief.wheel_iff _ (by omega) hm
  rw [card_slopes] at hm
  exact hN P (by omega) (by omega) X hX hb hc

end Directions.BandGap.Lift
