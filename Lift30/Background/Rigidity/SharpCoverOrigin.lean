module

public import Lift30.Background.Rigidity.SharpCoverAxis

/-!
# Translate the axis midpoint to one without a fixed vertex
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
structure Hollow (A : Finset G) : Prop extends Edge A where
  inv : ∀ {x}, x∈A → x⁻¹∈A

theorem rooted (hh : IsFiniteSubgroup H)
    (hi : Set.InjOn (fun x : G => x*x) (↑H)) (hz : z∈H) : ∃ p∈H, p*p=z := by
  have he : H.image (fun x => x*x)=H := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun _ hx => hh.mul_mem hx hx) (card_image_of_injOn hi).ge
  exact mem_image.mp (he.symm.subset hz)

theorem Edge.normalize (bnd : Edge A) (hi : SqInj A) :
    ∃ B : Finset G, Hollow B ∧ B.card=A.card ∧ restricted B=restricted A := by
  obtain ⟨c,h⟩ := bnd.axis
  obtain ⟨p,hp,he⟩ := rooted bnd.group hi h.live
  let B := translate p⁻¹ A
  have hs := bnd.group.inv_mem hp
  have hl : restricted B=restricted A := (move_labels ..).trans
    (bnd.group.translate_eq (bnd.group.mul_mem hs hs))
  have hx : B.card=A.card := card_translate ..
  have ht : lost B=lost A := by rw [lost,lost,hl,hx]
  have hh : B⊆restricted B := by
    rw [hl]
    exact image_subset_iff.mpr fun _ ha => bnd.group.mul_mem hs (bnd.sub ha)
  have hk : (torsion B).card≤1 := by
    rw [torsion,show B/B=A/A from move_quots ..]
    exact bnd.quota
  have hm : Full B 1 := ⟨hx.symm ▸ bnd.large,hh,hl.symm ▸ bnd.group,hk,bnd.parity⟩
  refine ⟨B,⟨⟨hm,by have := bnd.depth;omega,by rw [hx,ht,bnd.size]⟩,?_⟩,hx,hl⟩
  intro x hv
  obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hv
  have hh' : c/y∈A := bnd.full_pair h hy
  rw [←he,div_eq_mul_inv,mul_assoc] at hh'
  apply mem_translate_inv.mpr
  rwa [inv_inv,mul_inv,inv_inv]


theorem Hollow.axis₁ (f : Hollow A) : Axis A 1 := by
  obtain ⟨c,hc⟩ := f.axis
  have hh : paired A 1=A := by
    ext x
    rw [paired_mem,one_div]
    exact and_iff_left_of_imp f.inv
  have he := paired_card A (1:G)
  rw [hh,f.size] at he
  have hd := (diag_le A 1).trans f.quota
  have hv : 0<excess A 1 := by unfold excess;have := f.depth;omega
  rwa [hc.only hv]

theorem Hollow.nonfixed (f : Hollow A) (hx : x∈A) : x*x≠1 :=
  f.fixed_free f.axis₁ hx

theorem Hollow.missing (f : Hollow A) : 1∉A := fun h => f.nonfixed h (one_mul _)

end Pressure.Cover

end Directions
