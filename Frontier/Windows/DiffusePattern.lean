/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseMeets

/-!
# Any repeated speed and one sparse class force a rooted diagram
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable {P : Flow Ω} {ω : Ω} {i k : ℤ} {t a T C L : ℕ}

theorem Travelling.bounded (h : P.Travelling ω) (i : ℤ) :
    ∃ C : ℕ, P.BoundedTrack ω C i := by
  obtain ⟨C,hC⟩ := exists_nat_gt |P.speed ω i|
  have ht : ∀ᶠ t in cofinite, (P.rank ω t i).natAbs ≤ C*t.natAbs := by
    filter_upwards [(h i).abs.eventually (eventually_lt_nhds hC),
      show ∀ᶠ t : ℤ in cofinite, t ≠ 0 from eventually_cofinite.mpr (by simp)]
      with t hh hn
    rw [abs_div,div_lt_iff₀ (abs_pos.mpr (by exact_mod_cast hn))] at hh
    have he : |P.rank ω t i| ≤ (C:ℤ)*|t| := by exact_mod_cast hh.le
    rw [←Int.natCast_natAbs,←Int.natCast_natAbs] at he
    exact_mod_cast he
  obtain ⟨M,hM⟩ := ((eventually_cofinite.mp ht).image
    (fun t => (P.rank ω t i).natAbs)).bddAbove
  refine ⟨C+M,fun t => ?_⟩
  rw [add_mul,mul_add,mul_add]
  by_cases hh : (P.rank ω t i).natAbs ≤ C*t.natAbs
  · omega
  have hb : (P.rank ω t i).natAbs ≤ M := hM (Set.mem_image_of_mem _ hh)
  omega

theorem BoundedTrack.mono {D : ℕ} (h : P.BoundedTrack ω C i) (hc : C ≤ D) :
    P.BoundedTrack ω D i := fun t => (h t).trans (Nat.mul_le_mul_right _ hc)

theorem BoundedTrack.inside
    (h : P.BoundedTrack (P.root ω t a) C (P.renumber ω t a i)) (ht : t < T) (ha : a < T) :
    i ∈ Tail.axis ((C+1)*T) := by
  have hh := h (-(t:ℤ))
  rw [renumber,P.rank_root,add_neg_cancel,P.initial,Int.natAbs_neg,Int.natAbs_natCast] at hh
  have hb := hh.trans (Nat.mul_le_mul_left C (Nat.succ_le_of_lt ht))
  rw [Tail.axis,mem_Icc]
  rw [add_mul,one_mul]
  omega

theorem Spread.clear (h : P.Spread ω) (hd : P.Travelling ω)
    (hf : Rich.FiniteClasses (P.together ω)) (hn : ¬Injective (P.speed ω))
    (hy : ∃ i, P.Sparse ω i) : ∃ L t x u y z, P.Clear ω L t x u y z ∧ P.Sparse ω y := by
  obtain ⟨x,u,hxu⟩ := follower_of_noninjective hn
  obtain ⟨y,hy',hxy'⟩ := h hy {x}
  have hxy := (hxy' x (mem_singleton_self _)).symm
  let H := insert x (insert y ((hf x y).toFinset ∪ (hf u y).toFinset))
  obtain ⟨z,_,hz⟩ := h hy H
  have hxz := (hz x (mem_insert_self ..)).symm
  have hyz := (hz y (mem_insert_of_mem (mem_insert_self ..))).symm
  have hzo : z ∉ H := fun he => hz z he rfl
  have hs := exists_swap (F := P) (ω := ω) hd
  obtain ⟨t,ht⟩ := hs x y hxy
  obtain ⟨i,hi⟩ := hs x z hxz
  obtain ⟨j,hj⟩ := hs y z hyz
  obtain ⟨k,hk⟩ := hs u z (hxu.2.1 ▸ hxz)
  obtain ⟨l,hl⟩ := hs u y (hxu.2.1 ▸ hxy)
  let L := (i-t).natAbs + (j-t).natAbs + (k-t).natAbs + (l-t).natAbs
  simp only [H,mem_insert,mem_union,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_or] at hzo
  refine ⟨L,t,x,u,y,z,⟨⟨hxu,ht,?_,?_,?_,?_⟩,hzo.2.2⟩,hy'⟩
  all_goals rw [P.near_iff]
  · exact ⟨i,by unfold L; omega,by unfold L; omega,hi⟩
  · exact ⟨j,by unfold L; omega,by unfold L; omega,hj⟩
  · exact ⟨k,by unfold L; omega,by unfold L; omega,hk⟩
  · exact ⟨l,by unfold L; omega,by unfold L; omega,hl⟩

theorem Spread.diagram (h : P.Spread ω) (hd : P.Travelling ω)
    (hf : Rich.FiniteClasses (P.together ω)) (hn : ¬Injective (P.speed ω))
    (hy : ∃ i, P.Sparse ω i) (hs : P.Separated ω)
    (hs' : ∀ t a i, P.Sparse (P.root ω t a) (P.renumber ω t a i) ↔ P.Sparse ω i)
    (hd' : ∀ t a, P.Travelling (P.root ω t a)) :
    ∃ L C t a, P.Diagram (P.root ω t a) L C := by
  obtain ⟨L,t,x,u,y,z,hc,hy⟩ := h.clear hd hf hn hy
  let a := P.rank ω t x
  have hx : P.renumber ω t a x = 0 := sub_self _
  have he := (hs.clear L t a x u y z).mpr hc
  rw [hx] at he
  choose f hf using (hd' t a).bounded
  let r := P.renumber ω t a
  let H : Finset ℤ := {0,r u,r y,r z}
  refine ⟨L,H.sup f,t,a,r u,r y,r z,he,(hs' t a y).mpr hy,fun i hi => ?_⟩
  exact (hf i).mono (le_sup (f:=f) hi)

theorem Diagram.unpack (h : P.Diagram (P.root ω t a) L C)
    (hs : P.Separated ω)
    (hs' : ∀ t a i, P.Sparse (P.root ω t a) (P.renumber ω t a i) ↔ P.Sparse ω i)
    (ht : t < T) (ha : a < T) :
    ∃ x u y z, P.rank ω t x = a ∧ P.Clear ω L t x u y z ∧ P.Sparse ω y ∧
      x ∈ Tail.axis ((C+1)*T) ∧ u ∈ Tail.axis ((C+1)*T) ∧
      y ∈ Tail.axis ((C+1)*T) ∧ z ∈ Tail.axis ((C+1)*T) := by
  obtain ⟨u',y',z',hc,hy,hb⟩ := h
  obtain ⟨x,hx⟩ := (P.renumber_bij ω t a).2 0
  obtain ⟨u,rfl⟩ := (P.renumber_bij ω t a).2 u'
  obtain ⟨y,rfl⟩ := (P.renumber_bij ω t a).2 y'
  obtain ⟨z,rfl⟩ := (P.renumber_bij ω t a).2 z'
  rw [←hx] at hb
  refine ⟨x,u,y,z,sub_eq_zero.mp hx,(hs.clear L t a x u y z).mp (by rw [hx];exact hc),(hs' _ _ _).mp hy,?_,?_,?_,?_⟩
  all_goals exact BoundedTrack.inside (hb _ (by simp)) ht ha

end Flow

end Directions.BandGap.Lift.Rank.Wild
