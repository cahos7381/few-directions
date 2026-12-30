module

public import Lift30.Background.Groups.WeightDiagonal

/-!
# Counting repeated undirected products by their endpoints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}

def endpoints (A : Finset G) (z : G) := A.filter fun x => z∈translate x A ∧ x*x≠z

def excess (A : Finset G) (z : G) := (endpoints A z).card-2

theorem split (A : Finset G) (z : G) :
    (endpoints A z).card+diag A z=s A z := by
  let S := A.filter fun x => z∈translate x A
  have h : (S.filter fun x => x*x=z)=(A.filter fun x => x*x=z) := by
    ext x
    simp only [S,mem_filter]
    constructor
    · exact fun hx => ⟨hx.1.1,hx.2⟩
    exact fun hx => ⟨⟨hx.1,mem_translate_iff.mpr ⟨x,hx.1,hx.2⟩⟩,hx.2⟩
  have hd := S.card_filter_add_card_filter_not (fun x => x*x=z)
  rw [h,add_comm] at hd
  simpa only [S,filter_filter,diag,s,endpoints] using hd

theorem endpoint (hx : x∈A) (hy : y∈A) (hn : x≠y) : x∈endpoints A (x*y) :=
  mem_filter.mpr ⟨hx,mem_translate_iff.mpr ⟨y,hy,rfl⟩,fun he => hn (mul_left_cancel he)⟩

theorem two (hz : z∈restricted A) : 2≤(endpoints A z).card := by
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_restricted.mp hz
  have hs : ({x,y} : Finset G)⊆endpoints A (x*y) := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨endpoint hx hy hn,by rw [mul_comm];exact endpoint hy hx hn.symm⟩
  simpa [hn] using card_le_card hs

theorem empty (hz : z∉restricted A) : endpoints A z=∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨ha,hv,hn⟩ := mem_filter.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hv
  exact hz (mul_mem_restricted ha hy (fun h => hn (by rw [h])))

theorem density (A : Finset G) (z : G) :
    s A z=diag A z+(if z∈restricted A then 2 else 0)+excess A z := by
  rw [←split,excess]
  split
  · rename_i h
    have := two h
    omega
  · rename_i h
    rw [empty h,card_empty]
    omega

end Pressure

end Directions
