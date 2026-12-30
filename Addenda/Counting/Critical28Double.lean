module

public import Addenda.Counting.Critical28Champion

/-!
# Every affine class has two different rotation orbits
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

theorem twice {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ)
    (hs : ∀ x∈S, ∃ y∈S, f x=f y ∧ g x≠g y)
    (ht : ∀ x y, g x=g y → f x=f y) :
    (S.image f).card*2≤(S.image g).card := by
  let G (b : β) := (S.filter fun x => f x=b).image g
  have hd : (↑(S.image f) : Set β).PairwiseDisjoint G := by
    intro b _ c _ he
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,hg⟩ := mem_image.mp hz'
    exact he ((mem_filter.mp hx).2.symm.trans ((ht _ _ hg.symm).trans (mem_filter.mp hy).2))
  have hm : (S.image f).biUnion G⊆S.image g := by
    intro z hz
    obtain ⟨b,_,ht⟩ := mem_biUnion.mp hz
    exact image_mono g (filter_subset _ S) ht
  apply le_trans _ (card_le_card hm)
  rw [card_biUnion hd,←smul_eq_mul,←sum_const]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨y,hy,he,hne⟩ := hs _ hx
  rw [←card_pair hne]
  exact card_le_card (insert_subset (mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩))
    (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_filter.mpr ⟨hy,he.symm⟩))))

theorem solution_rigid (hr : RigidChoice T) (s : Solution A T) : RigidChoice A := by
  intro c hc
  apply hr
  rw [←s.labels]
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  rw [←mul_assoc]
  exact mul_mem_mul (hc _ hx) hy

theorem pair_spin (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (ho : Odd T.card) (hw : T.card*h+7≤2*n) (hp : P∈samples T h n) :
    ∃ Q∈samples T h n, affineClass P=affineClass Q ∧ spin h P≠spin h Q := by
  obtain ⟨X,hx,hs⟩ := mem_biUnion.mp hp
  have f := (in_catalogue ht ho).mp hx
  have hn : Phase.target h≠0 := by
    intro he
    have hc := Phase.target_pow hh
    rw [he,zero_pow hh.ne'] at hc
    norm_num at hc
  have hf : shift (Phase.target h) P ∈(Phase.lift h (-X)).powersetCard n := by
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hs
    have hsub : shift (Phase.target h) P⊆shift (Phase.target h) (Phase.lift h X) := image_mono _ hs
    rw [lift_scale hh hn,Phase.target_pow hh,Turn.Neck.turned] at hsub
    exact mem_powersetCard.mpr ⟨hsub,by rw [shift_size hn,he]⟩
  refine ⟨_,mem_biUnion.mpr ⟨_,(in_catalogue ht ho).mpr f.neg,hf⟩,
    by rw [shift_rotate hn,affineClass_image],fun he => ?_⟩
  have hq := spin_power hh he
  rw [(f.dense hh hw hs).all_phases,(f.neg.dense hh hw hf).all_phases] at hq
  exact (solution_rigid hr f).not_neg hq.symm

theorem half_turns (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hw : T.card*h+7≤2*n) :
    (circular T h n).card*2≤(catalogue T).card*turns (k*h) h n := by
  rw [←spin_card ht hh hk hw]
  apply twice (samples T h n) affineClass (spin h)
    (fun _ hp => pair_spin ht hr hh ⟨k-1,by omega⟩ hw hp)
  intro P Q h
  obtain ⟨x,hx,rfl⟩ := (spin_eq hh).mp h
  rw [shift_rotate (unit_ne (roots_unit hh hx)),affineClass_image]

end Critical

end Bands
end Directions
