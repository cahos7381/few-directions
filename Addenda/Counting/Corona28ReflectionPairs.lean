module

public import Addenda.Counting.Corona28Reflection

/-!
# Affine counts without a reflection of the support
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


theorem projected_lift (hh : 0<h) (ht : UnitSet T) : proj h (Phase.lift h T)=T :=
  projection hh ht

theorem no_reflection_motion (ht : UnitSet T) (hh : 0<h) (hm : ¬Reflected T)
    (hp : P*P=Phase.lift h T) (hq : Q*Q=Phase.lift h T) (ha : a≠0) :
    shift a P⁻¹≠Q := by
  intro he
  rw [←flip_eq] at he
  rw [←he,flip_pair,hp] at hq
  have hw := congrArg (proj h) hq
  rw [projected_flip,projected_lift hh ht] at hw
  exact hm ⟨_,pow_ne_zero _ (pow_ne_zero _ ha),hw⟩

theorem spin_pairs (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hw : T.card*h+7≤2*n) (hn : 5≤n) (hm : ¬Reflected T) :
    (circular T h n).card*2=(catalogue T).card*Bands.turns (k*h) h n := by
  apply le_antisymm (half_turns ht hr hh hk hw)
  rw [←spin_card ht hh hk hw,circular]
  have ho : Odd T.card := ⟨k-1,by omega⟩
  have he (P) (hp : P∈samples T h n) := samples_valid ht ho hh hw hp
  have hv : Exact (Phase.lift h T) h :=
    (lift_period hh T).exact hh (by rw [projection hh ht];exact hr)
  apply image_per_label
  intro P hp
  obtain ⟨hu,hc,-,hl⟩ := he _ hp
  have hs : ((samples T h n).filter (fun Q => affineClass Q=affineClass P)) ⊆
      rotations (samples T h n) P := by
    intro Q hq
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    obtain ⟨hq₀,-,-,hl'⟩ := he _ hq
    obtain ⟨a,ha,ha'⟩ := (Turn.Neck.affine_iff hu hq₀ (by omega)).mp hq'.symm
    exact mem_filter.mpr ⟨hq,a,ha,ha'.resolve_right (no_reflection_motion ht hh hm hl hl' ha)⟩
  exact (card_le_card (image_mono (spin h) hs)).trans
    (twin_bound hh hv (fun _ h => (he _ h).2.2.2) P)

theorem affine_pairs (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) (hm : ¬Reflected T) :
    (Bands.fibre T h n).ncard*2=(catalogue T).card*Bands.turns (k*h) h n := by
  rw [fibre_circular ht hr hh hk hn hw (fun h => hs h.2.2),Set.ncard_coe_finset]
  exact spin_pairs ht hr hh hk hw (by have := hn.1;omega) hm

theorem at_least_per_image {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (f : α → β) (g : α → γ)
    (he : ∀ x y, g x=g y → f x=f y)
    (hl : ∀ x∈A, m≤((A.filter (fun z => f z=f x)).image g).card) :
    (A.image f).card*m≤(A.image g).card := by
  let F (y : β) := (A.filter (fun x => f x=y)).image g
  have hd : (↑(A.image f) : Set β).PairwiseDisjoint F := by
    intro b _ c _ hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,hg⟩ := mem_image.mp hz'
    exact hne ((mem_filter.mp hx).2.symm.trans ((he _ _ hg.symm).trans (mem_filter.mp hy).2))
  have hm : (A.image f).biUnion F⊆A.image g := by
    intro _ hz
    obtain ⟨b,-,hb⟩ := mem_biUnion.mp hz
    exact image_mono g (filter_subset _ A) hb
  apply le_trans _ (card_le_card hm)
  rw [card_biUnion hd,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hl _ hx

theorem spin_projects (hh : 0<h) (B : Finset (Finset ℂ)) :
    (B.image (proj h)).card≤(B.image (spin h)).card := by
  have hv : (B.image (proj h)).card ≤ (B.image (spin h)).card*1 := by
    apply image_per_label
    intro P _
    have ht : ((B.filter fun Q => spin h Q=spin h P).image (proj h))⊆{proj h P} := by
      intro X hx
      obtain ⟨Q,hq,rfl⟩ := mem_image.mp hx
      exact mem_singleton.mpr (spin_power hh (mem_filter.mp hq).2)
    exact (card_le_card ht).trans (card_singleton _).le
  rwa [mul_one] at hv

end Directions.Corona
