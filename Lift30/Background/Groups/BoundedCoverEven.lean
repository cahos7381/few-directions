module

public import Lift30.Background.Groups.BoundedCoverMod

/-!
# The mixed first moment rules out two fixed points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
theorem even_exclusion (bnd : Centered A 2) (hi : CubeInj A) (hd : lost A%3=2) : False := by
  have hv (z) (hz : z∈restricted A) :
      2+(if z∈endpoints A 1 then 3 else 0)≤mixed A z := by
    have hm := bnd.mod hi hd hz
    split
    · rename_i hh
      obtain ⟨ha,hb⟩ := mate_mem.mp hh
      have ha' := (paired_mem.mp ha).1
      let T := A.filter fun x => x*x=1
      have ht : T.card=2 := bnd.focus.full
      have hsub : insert z T⊆A.filter fun x => z/(x*x)∈A := by
        rw [insert_subset_iff]
        refine ⟨mem_filter.mpr ⟨ha',?_⟩,?_⟩
        · rw [div_mul_eq_div_div,div_self',one_div]
          exact bnd.inv ha'
        intro x hx
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,by rwa [he,div_one]⟩
      have hs : 3≤mixed A z := by
        have h := card_le_card hsub
        rw [card_insert_of_notMem (by simp [T,hb] : z∉T),ht] at h
        exact h
      omega
    omega
  have h₁ := sum_le_sum (s:=restricted A) (fun x hx => hv x hx)
  have he : endpoints A 1⊆restricted A := (show endpoints A 1⊆A from filter_subset ..).trans bnd.sub
  rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr he,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,bnd.total,bnd.focus.sizes.1] at h₁
  have := budget A
  have := bnd.size
  omega

end Pressure.Cover

end Directions
