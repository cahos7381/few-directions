module

public import Lift30.Background.Rigidity.ShellPeriodPrime

/-!
# The roots generate the entire even grid
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B T V : Finset G}
  {x y z a b c : G} {n k l p i j N r : ℕ}
variable {f g : FieldFn G}
variable {u v : FieldFn G} {C : Set (Grid r)}
variable {v w : Grid r} {L : AddSubgroup (Grid r)}

theorem negative (i : Fin r) : unitVec i false= -unitVec i true := by
  rw [unitVec,unitVec,←Pi.single_neg]
  rfl

theorem generate (hr : 2≤r) (hl : ∀ x∈tile r, x∈L) : evenGrid r≤L := by
  let q := QuotientAddGroup.mk' L
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have hij : i≠j := by intro h;exact Nat.zero_ne_one (congrArg Fin.val h)
  have ht (x : Grid r) (hx : x∈tile r) : q x=0 := (QuotientAddGroup.eq_zero_iff _).mpr (hl x hx)
  have he (k : Fin r) : q (unitVec k true)=q (unitVec i true) := by
    by_cases hn : k=i
    · rw [hn]
    have hv := ht _ ((tile_iff (by omega : 0<r)).mpr
      (Or.inr ⟨k,i,true,false,hn,rfl⟩))
    rwa [negative,←sub_eq_add_neg,map_sub,sub_eq_zero] at hv
  have hv := ht _ ((tile_iff (by omega : 0<r)).mpr
    (Or.inr ⟨i,j,true,true,hij,rfl⟩))
  rw [map_add,he j] at hv
  intro x hx
  obtain ⟨b,hb⟩ := even_iff.mp hx
  have hq : q x=0 := by
    rw [←weight_eq q]
    change (∑ k, x k • q (unitVec k true))=0
    simp_rw [he]
    rw [←sum_smul,hb,mul_comm,mul_smul,two_zsmul,hv,smul_zero]
  exact (QuotientAddGroup.eq_zero_iff _).mp hq

def periods (r k : ℕ) (u : Grid r → ℤ) : AddSubgroup (Grid r) where
  carrier := {v | ∀ x, u (x-k • v)=u x}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    rw [smul_add,←sub_sub,hb,ha]
  neg_mem' := by
    intro a ha x
    rw [smul_neg,sub_neg_eq_add]
    exact (show _=u _ from ha (x+k • a) |>.symm).trans (by rw [add_sub_cancel_right])

open Multiplicative

theorem all_periods (hr : 2≤r) (hc : fills C) :
    evenGrid r≤periods r (modulus r) (fun x => occupied (by omega) C (ofAdd x)) := by
  apply generate hr
  intro z hz x
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  have he := rank_period hr hc (ofAdd x) ha
  exact he

theorem occupies (hr : 0<r) (C : Set (Grid r)) (hv : v∈evenGrid r) :
    occupied hr C (ofAdd v)=1 ↔ v∈C := by
  simp [occupied,adjust,hv]

theorem translate_iff (hr : 2≤r) (hc : fills C) (x : Grid r) (hv : v∈evenGrid r) :
    x-modulus r • v∈C ↔ x∈C := by
  have hh := (evenGrid r).nsmul_mem hv (modulus r)
  by_cases hx : x∈evenGrid r
  · rw [←occupies (by omega : 0<r) C hx,
      ←occupies (by omega : 0<r) C ((evenGrid r).sub_mem hx hh)]
    exact eq_iff_eq_cancel_right.mpr (all_periods hr hc hv x)
  have ht : x-modulus r • v∉C := fun h => hx (by simpa using (evenGrid r).add_mem (hc.1 h) hh)
  exact iff_of_false ht (fun h => hx (hc.1 h))

theorem translate_add (hr : 2≤r) (hc : fills C) (x : Grid r) (hv : v∈evenGrid r) :
    x+modulus r • v∈C ↔ x∈C := by
  simpa using translate_iff hr hc x ((evenGrid r).neg_mem hv)

end Shell.Flow

end Directions
