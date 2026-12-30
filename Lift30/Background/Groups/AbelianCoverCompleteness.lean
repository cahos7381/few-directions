module

public import Lift30.Background.Groups.AbelianCoverStructure

/-!
# Converse construction from two punctured axes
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
theorem axis_covers (h : IsFiniteSubgroup X) (hs : X.card=5)
    (hz : z∈X) (ha : X.erase 1⊆A) : z∈restricted A := by
  have hi : Set.InjOn (fun u : G => u*u) (↑X) := by
    simpa only [sq] using subgroup_inj h (l:=2) (by rw [hs];decide)
  obtain ⟨p,hp,hv⟩ := rooted h hi hz
  let W : Finset G := {1,z,p}
  have hw : W.card≤3 := (card_insert_le ..).trans (Nat.add_le_add_right card_le_two _)
  obtain ⟨x,hx,h'⟩ := exists_mem_notMem_of_card_lt_card (show W.card<X.card by omega)
  simp only [W,mem_insert,mem_singleton,not_or] at h'
  have ht : z/x≠1 := fun he => h'.2.1 (div_eq_one.mp he).symm
  have hn : z/x≠x := by
    intro he
    have hh : z=x*x := div_eq_iff_eq_mul.mp he
    exact h'.2.2 (hi hx hp (hh.symm.trans hv.symm))
  exact mem_restricted.mpr ⟨x,ha (mem_erase.mpr ⟨h'.1,hx⟩),z/x,
    ha (mem_erase.mpr ⟨ht,h.div_mem hz hx⟩),hn.symm,mul_div_cancel ..⟩

theorem Cross.contains (f : Cross H X Y) : axes X Y⊆H :=
  (erase_subset ..).trans (union_subset f.xsub f.ysub)

theorem Cross.complete (f : Cross H X Y) : restricted (axes X Y)=H := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨x,hx,y,hy,-,rfl⟩ := mem_restricted.mp hz
    exact f.group.mul_mem (f.contains hx) (f.contains hy)
  have hx' : X.erase 1⊆axes X Y := by rw [axes,erase_union_distrib];exact subset_union_left
  have hy' : Y.erase 1⊆axes X Y := by rw [axes,erase_union_distrib];exact subset_union_right
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp (f.product.symm.subset hz)
  by_cases ha : x=1
  · rw [ha,one_mul]
    exact axis_covers f.right f.yl hy hy'
  by_cases hb : y=1
  · rw [hb,mul_one]
    exact axis_covers f.left f.xl hx hx'
  have hn : x≠y := by
    intro h
    have hm : y∈X∩Y := mem_inter.mpr ⟨h ▸ hx,hy⟩
    rw [f.intersection,mem_singleton] at hm
    contradiction
  exact mul_mem_restricted (hx' (mem_erase.mpr ⟨ha,hx⟩)) (hy' (mem_erase.mpr ⟨hb,hy⟩)) hn

theorem Cross.translated (f : Cross H X Y) (hp : p∈H) :
    restricted (translate p (axes X Y))=H := by
  rw [move_labels,f.complete,f.group.translate_eq (f.group.mul_mem hp hp)]

end Pressure.Cover

end Directions
