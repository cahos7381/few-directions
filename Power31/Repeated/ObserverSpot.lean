/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverFast

/-!
# A typical repeated class produces a sighted crossing
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Flow

open MeasureTheory Topology Function Average

variable {Ω : Type*} {P : Flow Ω} {ω : Ω} {d i j k : ℤ}
  {v : ℤ → ℝ} {u r : ℝ} {a M : ℕ}


theorem Three.ordered (h : P.Three ω) :
    ∃ i j k, P.speed ω i < P.speed ω j ∧ P.speed ω j < P.speed ω k := by
  obtain ⟨i,j,k,hij,hik,hjk⟩ := h
  rcases lt_or_gt_of_ne hij with h|h
  · rcases lt_or_gt_of_ne hjk with h'|h'
    · exact ⟨i,j,k,h,h'⟩
    rcases lt_or_gt_of_ne hik with h''|h''
    · exact ⟨i,k,j,h'',h'⟩
    exact ⟨k,i,j,h'',h⟩
  rcases lt_or_gt_of_ne hik with h'|h'
  · exact ⟨j,i,k,h,h'⟩
  rcases lt_or_gt_of_ne hjk with h''|h''
  · exact ⟨j,k,i,h'',h'⟩
  exact ⟨k,j,i,h'',h⟩

theorem Atomic.follower (ha : P.Atomic ω) (i : ℤ) :
    ∃ x u, P.speed ω x = P.speed ω i ∧ P.Follows ω x u := by
  obtain ⟨k,hk,hkv⟩ := ha.outside i {i}
  have h₁ : ∃ x y, P.speed ω x = P.speed ω i ∧ x < y ∧ P.speed ω x = P.speed ω y := by
    rcases lt_or_gt_of_ne (show k ≠ i by simpa using hk) with h|h
    · exact ⟨k,i,hkv,h,hkv⟩
    exact ⟨i,k,rfl,h,hkv.symm⟩
  obtain ⟨x,y,hvx,hxy,he⟩ := h₁
  obtain ⟨u,⟨hu,hv⟩,hmin⟩ := Int.exists_least_of_bdd
    (P:=fun u => x < u ∧ P.speed ω x = P.speed ω u)
    ⟨x,fun _ h => h.1.le⟩ ⟨y,hxy,he⟩
  exact ⟨x,u,hvx,hu,hv,fun j hj hj' hv' => hj'.not_ge (hmin _ ⟨hj,hv'⟩)⟩

theorem Atomic.crossing (ha : P.Atomic ω) (hd : P.Travelling ω)
    (hf : Rich.FiniteClasses (P.together ω)) (h₃ : P.Three ω) :
    ∃ L t x u y z, P.Clear ω L t x u y z ∧ P.speed ω x < P.speed ω z ∧
      P.speed ω z < P.speed ω y := by
  obtain ⟨i,j,y,hi,hj⟩ := h₃.ordered
  obtain ⟨x,u,hx,hxu⟩ := ha.follower i
  let H := (hf x y).toFinset ∪ (hf u y).toFinset
  obtain ⟨z,hz,hzv⟩ := ha.outside j H
  have hxz : P.speed ω x < P.speed ω z := by rwa [hx,hzv]
  have hzy : P.speed ω z < P.speed ω y := by rwa [hzv]
  have hxy := hxz.trans hzy
  have hs := exists_swap (F:=P) (ω:=ω) hd
  obtain ⟨t,ht⟩ := hs x y hxy.ne
  obtain ⟨c,hc⟩ := hs x z hxz.ne
  obtain ⟨b,hb⟩ := hs y z hzy.ne'
  obtain ⟨p,hp⟩ := hs u z (by rw [← hxu.2.1];exact hxz.ne)
  obtain ⟨r,hr⟩ := hs u y (by rw [← hxu.2.1];exact hxy.ne)
  let L := (c-t).natAbs + (b-t).natAbs + (p-t).natAbs + (r-t).natAbs
  simp only [H,mem_union,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_or] at hz
  refine ⟨L,t,x,u,y,z,⟨⟨hxu,ht,?_,?_,?_,?_⟩,hz⟩,hxz,hzy⟩
  all_goals rw [P.near_iff]
  · exact ⟨c,by unfold L;omega,by unfold L;omega,hc⟩
  · exact ⟨b,by unfold L;omega,by unfold L;omega,hb⟩
  · exact ⟨p,by unfold L;omega,by unfold L;omega,hp⟩
  · exact ⟨r,by unfold L;omega,by unfold L;omega,hr⟩

theorem Atomic.rooted (ha : P.Atomic ω) (hd : P.Travelling ω)
    (hf : Rich.FiniteClasses (P.together ω)) (h₃ : P.Three ω)
    (hs : P.Separated ω) :
    ∃ t r L k d j, P.Clear (P.root ω t r) L 0 0 k d j ∧
      P.speed (P.root ω t r) 0 < P.speed (P.root ω t r) j ∧
      P.speed (P.root ω t r) j < P.speed (P.root ω t r) d := by
  obtain ⟨L,t,x,u,y,z,hc,h₁,h₂⟩ := ha.crossing hd hf h₃
  let r := P.rank ω t x
  let f := P.renumber ω t r
  have hx : f x = 0 := sub_self _
  refine ⟨t,r,L,f u,f y,f z,?_⟩
  have he : P.Clear (P.root ω t r) L 0 (f x) (f u) (f y) (f z) :=
    (hs.clear L t r x u y z).mpr hc
  rw [hx] at he
  refine ⟨he,?_⟩
  rw [←hx]
  simpa only [f,renumber,P.speed_root] using And.intro h₁ h₂

theorem beacon_exists (ha : P.Atomic ω) (hd : P.Travelling ω) (hs : P.Single ω)
    (he : P.Separated ω) (hp : P.HasRayPlots ω)
    (hw : Windows (P.grid ω) (P.speed ω) (P.speed ω))
    (hj : P.speed ω 0 < P.speed ω j) (hy : P.speed ω j < P.speed ω d)
    (hc : P.Swap ω 0 0 d) : ∃ a, 0 < a ∧ P.Beacon ω a 0 0 d := by
  obtain ⟨a,ha',hfast⟩ := fast_exists hd hs hw hj hy hc
  obtain ⟨b,hroom⟩ := ha.room hd hs he hp (hj.trans hy) hc
  refine ⟨a+b,by omega,hc,hj.trans hy,?_,?_⟩
  · intro i s hi hs'
    exact (hfast _ _ hi hs').trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  intro M hM
  obtain ⟨v,p,w,r,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hroom M hM
  have hb := Nat.mul_le_mul_right M (Nat.le_add_left b a)
  exact ⟨v,p,w,r,h₁,h₂,h₃,h₄.trans hb,h₅,h₆,h₇,h₈.trans hb⟩

end Directions.BandGap.Lift.Rank.Wild.Flow
