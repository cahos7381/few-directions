module

public import Lift30.Background.Orders.Corona28Frame

/-!
# The hierarchy of rational angle classes

The existence of an affine chart with at most 2k−3 rational angle
classes characterizes the ellipse-or-centre criterion below
(2−1/k)n, for n large in terms of k. The strictness is addressed
separately. This does not assume or assert the global conic reduction.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Sight

variable {P Q R S D : Finset ℂ} {q r h k n m N : ℕ} {a b c p z : ℂ} {F G : PlaneMap}
    {A B H X : Finset ℂˣ}

/-- A finite direction set is covered by at most k classes modulo
rational angles, after an invertible affine change of coordinates. -/
def Fold (P : Finset ℂ) (k : ℕ) : Prop :=
  ∃ (F : PlaneMap) (h : ℕ), 0<h ∧ bands (P.image F) h ≤ k

theorem Fold.mono (hf : Fold P k) (hk : k≤r) : Fold P r := by
  obtain ⟨F,h,hh,ht⟩ := hf
  exact ⟨F,h,hh,ht.trans hk⟩

theorem Fold.ellipse (hf : Fold P k) (hg : General P) (hn : 2000≤P.card)
    (hk : (2*k)^3*Sight.constant < P.card) : EllipseOrCentre P := by
  obtain ⟨F,h,hh,ht⟩ := hf
  have hx := (Nat.mul_le_mul_right Sight.constant
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 ht) 3)).trans_lt hk
  obtain ⟨G,hG⟩ := (bands_round (hg.image_affine F)
    (by rw [card_image_of_injective _ F.injective];exact hn) hh
    (by rw [card_image_of_injective _ F.injective];exact hx)).ellipse
  exact ⟨F.trans G,fun _ hz => hG _ (mem_image_of_mem _ hz)⟩

theorem unit_bands (hu : UnitSet P) (hm : (lines P).card+5≤2*P.card) :
    ∃ h, 0<h ∧ Exact (codes P) h ∧ Odd (bands P h) ∧ 2*P.card≤(lines P).card+h := by
  obtain ⟨A,rfl⟩ := exists_lift hu
  have hP : (lines (coords A)).card=(restricted A).card := by
    rw [card_lines,card_codes_units hu]
  rw [hP,card_coords] at hm
  have hall := Turn.has_all hu hm
  have hA : A.Nonempty := card_pos.mp (by omega)
  let H := (A*A).mulStabilizer
  have hx : Completion A H (A*H) := ⟨hA,rfl,rfl,by rw [hall];omega⟩
  have ht := hx.balance
  have hb := card_le_card hx.contain
  have he : Exact (codes (coords A)) H.card := by
    rw [codes_units hu,←hall]
    exact exact_neg (full_order (hA.mul hA))
  refine ⟨H.card,hx.positive,he,?_,by rw [hP,←hall,card_coords];omega⟩
  have hc := he.periodic.bands hx.positive
  rw [hP,←hall] at hc
  rw [hx.size,←mul_assoc,←hc,←Nat.succ_mul] at ht
  have := Nat.eq_of_mul_eq_mul_right hx.positive ht
  refine ⟨(phases H.card A).card-1,?_⟩
  omega

theorem one_band (hh : 0<h) (hs : codes P ⊆ roots h) : bands P h ≤ 1 := by
  have hsub : (codes P).image (·^h) ⊆ {(1:ℂ)} :=
    image_subset_iff.mpr fun _ hz => mem_singleton.mpr ((mem_roots hh).mp (hs hz))
  exact (card_le_card hsub).trans_eq (card_singleton _)

theorem pattern_fold (hs : InPattern P p q h) : Fold P 1 := by
  obtain ⟨hh,_,F,_,he,_⟩ := pattern_codes hs
  have hq := hs.parameters.2.1
  have hp : 0<2*(q*h) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  exact ⟨F,_,hp,one_band hp (by rw [he];exact wheel_roots hq (by omega))⟩

theorem ellipse_folds (hg : General P) (he : EllipseOrCentre P)
    (hm : (lines P).card+7≤2*P.card) :
    ∃ k, Odd k ∧ (2*P.card-(lines P).card)*k ≤ (lines P).card ∧ Fold P k := by
  rcases he.cases with he|⟨x,hx,he⟩
  · obtain ⟨F,hF⟩ := he
    have hu : UnitSet (P.image F) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact hF z hz
    have hc := card_image_of_injective P F.injective
    have hl := card_lines_affine F P
    obtain ⟨h,hh,hs,ho,hb⟩ := unit_bands hu (by omega)
    refine ⟨_,ho,?_,F,h,hh,le_rfl⟩
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (by omega : 2*P.card-(lines P).card ≤ h)).trans_eq
      ((hs.periodic.bands hh).trans hl)
  obtain ⟨q,h,hs,_⟩ := centred_cyclic hg hx he hm
  have hn := Jet.lower hg (by omega)
  exact ⟨1,odd_one,by omega,pattern_fold hs⟩

/-- Below the k-layer threshold, a circular or centred sample needs at
most 2k−3 classes. This implication has no dependence on a huge constant. -/
theorem strict_fold (hg : General P) (he : EllipseOrCentre P) (hk : 2≤k)
    (hm : (lines P).card+7≤2*P.card)
    (hr : k*(lines P).card < (2*k-1)*P.card) : Fold P (2*k-3) := by
  obtain ⟨s,ho,hs,hf⟩ := ellipse_folds hg he hm
  apply hf.mono
  by_contra! hb
  have h₁ : 2*k-1 ≤ s := by obtain ⟨j,hj⟩ := ho;omega
  have h₂ := (Nat.mul_le_mul_left _ h₁).trans hs
  have h₃ := Nat.sub_add_cancel (show (lines P).card≤2*P.card by omega)
  have h₄ := Nat.sub_add_cancel (show 1≤2*k by omega)
  have h₅ := Nat.mul_lt_mul_of_pos_left hr (show 0<2 by decide)
  have hd := congrArg (fun a => (2*k-1)*a) h₃
  have ht := congrArg (fun a => a*(lines P).card) h₄
  linarith only [h₂,h₅,hd,ht]

theorem strict_fold_iff (hg : General P) (hn : 2000≤P.card) (hk : 2≤k)
    (hm : (lines P).card+7≤2*P.card) (hr : k*(lines P).card < (2*k-1)*P.card)
    (hc : (2*(2*k-3))^3*Sight.constant < P.card) :
    EllipseOrCentre P ↔ Fold P (2*k-3) :=
  ⟨fun he => strict_fold hg he hk hm hr,fun hf => hf.ellipse hg hn hc⟩

theorem five_thirds_iff (hg : General P) (hn : 2000≤P.card)
    (hm : 3*(lines P).card < 5*P.card) (hc : 216*Sight.constant < P.card) :
    EllipseOrCentre P ↔ Fold P 3 :=
  strict_fold_iff hg hn (by decide : 2≤3) (by omega) hm (by
    rw [show (2*(2*3-3))^3=(216:ℕ) by decide];exact hc)

theorem five_thirds_closed_iff (hg : General P) (hn : 2000≤P.card)
    (hm : 3*(lines P).card ≤ 5*P.card) (hc : 1000*Sight.constant < P.card) :
    EllipseOrCentre P ↔ Fold P 5 :=
  strict_fold_iff hg hn (by decide : 2≤4) (by omega) (by omega) (by
    rw [show (2*(2*4-3))^3=(1000:ℕ) by decide];exact hc)

end Directions.Corona

