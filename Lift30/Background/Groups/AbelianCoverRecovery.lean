module

public import Lift30.Background.Groups.AbelianCoverRays

/-!
# Recovering both axes and the unique center from the labelled vertices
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
theorem Cross.inverse (f : Cross H X Y) (hx : x∈axes X Y) : x⁻¹∈axes X Y := by
  obtain ⟨hn,hv⟩ := mem_erase.mp hx
  refine mem_erase.mpr ⟨by simpa using hn,?_⟩
  rcases mem_union.mp hv with h|h
  · exact mem_union_left _ (f.left.inv_mem h)
  exact mem_union_right _ (f.right.inv_mem h)

theorem Cross.recover (f : Cross H X Y) : (axes X Y).image radial={X,Y} := by
  rw [axes,erase_union_distrib,image_union]
  have hs (U : Finset G) (hu : IsFiniteSubgroup U) (hl : U.card=5) :
      (U.erase 1).image radial={U} := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(U.erase 1).card by
      rw [card_erase_of_mem hu.one_mem,hl];decide)
    apply Subset.antisymm
    · refine image_subset_iff.mpr fun y hy => mem_singleton.mpr ?_
      exact determines_line hu hl (mem_erase.mp hy).2 (mem_erase.mp hy).1
    exact singleton_subset_iff.mpr
      (mem_image.mpr ⟨_,hx,determines_line hu hl (mem_erase.mp hx).2 (mem_erase.mp hx).1⟩)
  rw [hs X f.left f.xl,hs Y f.right f.yl,singleton_union]

theorem Cross.around (f : Cross H X Y) (hp : p∈H) (he : A=translate p (axes X Y)) :
    Axis A (p*p) := by
  have ha : A.card=8 := by rw [he,card_translate,f.card]
  have hb : restricted A=H := by rw [he,f.translated hp]
  have hn := loss_spec A
  rw [hb,f.size,ha,show Nat.choose 8 2=28 by decide] at hn
  have hi : Set.InjOn (fun x : G => x*x) (↑H) := by
    simpa only [sq] using subgroup_inj f.group (l:=2) (by rw [f.size];decide)
  have ht : endpoints A (p*p)=A := by
    apply Subset.antisymm (filter_subset ..)
    rw [he]
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_translate_iff.mp hz
    have hh : x≠x⁻¹ := by
      intro h
      have hv : x*x=1 := (congrArg (x*·) h).trans (mul_inv_cancel _)
      exact (mem_erase.mp hx).1 (hi (f.contains hx) f.group.one_mem
        (hv.trans (one_mul _).symm))
    have hv : p*x*(p*x⁻¹)=p*p := by rw [mul_mul_mul_comm,mul_inv_cancel,mul_one]
    rw [←hv]
    exact endpoint (mem_translate hx) (mem_translate (f.inverse hx))
      (fun h => hh (mul_left_cancel h))
  exact ⟨by omega,by rw [excess,ht,ha];omega⟩

theorem Cross.unique (f : Cross H X Y) (g : Cross H U V) (hp : p∈H) (hq : q∈H)
    (he : translate p (axes X Y)=translate q (axes U V)) :
    p=q ∧ ({X,Y} : Finset (Finset G))={U,V} := by
  have hx := f.around hp rfl
  have hy := g.around hq he
  have ht := hy.only (z:=p*p) (by rw [hx.central];have := hx.loss;omega)
  have hi : Set.InjOn (fun x : G => x*x) (↑H) := by
    simpa only [sq] using subgroup_inj f.group (l:=2) (by rw [f.size];decide)
  have h := hi hp hq ht
  subst q
  have hm := congrArg (translate p⁻¹) he
  rw [translate_trans,inv_mul_cancel,translate_one,translate_trans,inv_mul_cancel,translate_one] at hm
  exact ⟨rfl,by rw [←f.recover,←g.recover,hm]⟩

end Pressure.Cover

end Directions
