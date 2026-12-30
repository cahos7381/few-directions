module

public import Lift30.Background.Rigidity.ShellTilingPrime

/-!
# Extending a tiling from the even grid to both parity classes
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
open Multiplicative
variable {v w : Grid r} {C : Set (Grid r)}

theorem single_bound (hr : 0<r) (hv : v∈tile r) (i : Fin r) :
    v i=-1 ∨ v i=0 ∨ v i=1 := by
  rcases (tile_iff hr).mp hv with rfl|⟨j,k,b,c,hjk,rfl⟩
  · simp
  simp only [Pi.add_apply,unitVec,Pi.single_apply]
  by_cases h : i=j
  · subst i
    rw [ite_eq_left rfl,ite_eq_right hjk]
    cases b <;> decide
  rw [ite_eq_right h]
  split <;> cases c <;> decide

theorem axis (hr : 4≤r) : ShellSet (tips r) where
  large := by rw [tip_card];omega
  inv := by
    intro a ha
    obtain ⟨⟨i,b⟩,-,rfl⟩ := mem_image.mp ha
    rw [←tip_neg]
    exact tip_mem _
  distinct := by
    intro a ha
    obtain ⟨t,-,rfl⟩ := mem_image.mp ha
    exact tip_ninv _
  miss := by
    intro a ha hm
    obtain ⟨⟨i,b⟩,-,rfl⟩ := mem_image.mp ha
    have he := single_bound (show 0<r by omega) (mem_image_of_mem toAdd hm) i
    change (unitVec i b+unitVec i b) i=-1 ∨ (unitVec i b+unitVec i b) i=0 ∨
      (unitVec i b+unitVec i b) i=1 at he
    simp only [Pi.add_apply,unitVec,Pi.single_eq_same] at he
    cases b <;> revert he <;> decide
  simple := fun hn => unique_root hn

def adjust (hr : 0<r) (v : Grid r) :=
  if v∈evenGrid r then v else v-unitVec ⟨0,hr⟩ true

theorem adjust_in (hr : 0<r) (v : Grid r) : adjust hr v∈evenGrid r := by
  rw [adjust]
  split
  · assumption
  rename_i hn
  rw [even_iff] at hn ⊢
  simp only [Pi.sub_apply,sum_sub_distrib,unit_sum,show sign true=1 by rfl]
  omega

theorem adjust_sub (hr : 0<r) (v : Grid r) (hw : w∈evenGrid r) :
    adjust hr (v-w)=adjust hr v-w := by
  have he : v-w∈evenGrid r ↔ v∈evenGrid r := by
    refine ⟨fun hv => ?_,fun hv => (evenGrid r).sub_mem hv hw⟩
    simpa using (evenGrid r).add_mem hv hw
  simp only [adjust,he]
  split
  · rfl
  exact sub_right_comm ..

def occupied (hr : 0<r) (C : Set (Grid r)) (z : Multiplicative (Grid r)) : ℤ :=
  if adjust hr (toAdd z)∈C then 1 else 0

theorem measure (hr : 0<r) (C : Set (Grid r)) (x : Multiplicative (Grid r))
    {z : Multiplicative (Grid r)} (hz : z∈restricted (tips r)) :
    occupied hr C (x/z^1)=(if adjust hr (toAdd x)-toAdd z∈C then 1 else 0) := by
  rw [pow_one,occupied,show toAdd (x/z)=toAdd x-toAdd z by rfl,
    adjust_sub hr _ (tile_sub hr (mem_image_of_mem toAdd hz))]

theorem exact_cover (hr : 0<r) (hc : fills C) :
    Perfect (restricted (tips r)) (occupied hr C) := by
  refine ⟨product_one hr,fun x => by rw [occupied];split <;> decide,?_⟩
  funext x
  obtain ⟨a,⟨ha,ht⟩,he⟩ := hc.2 _ (adjust_in hr (toAdd x))
  obtain ⟨z,hz,hv⟩ := mem_image.mp ht
  have hh (y) (hy : y∈restricted (tips r)) (hn : y≠z) :
      occupied hr C (x/y^1)=0 := by
    rw [measure hr C _ hy]
    apply ite_eq_right
    intro hm
    have hk := he _ ⟨hm,by rw [sub_sub_cancel];exact mem_image_of_mem toAdd hy⟩
    exact hn (toAdd.injective (by rw [hv,←hk,sub_sub_cancel]))
  rw [scan_apply,sum_eq_single_of_mem z hz hh,measure hr C _ hz,hv,sub_sub_cancel,ite_eq_left ha]

theorem dimension (hr : 4≤r) (hc : fills C) : r=4 := by
  have hv := (shell_limit (axis hr) (exact_cover (by omega) hc)).1
  rw [tip_card] at hv
  omega

end Shell.Flow

end Directions
