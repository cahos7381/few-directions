module

public import Lift30.Background.Groups.AbelianCoverCross

/-!
# All eight vertices lie on two punctured axes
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
theorem Hollow.classify (f : Hollow A) :
    ∃ X Y, Cross (restricted A) X Y ∧ A=axes X Y := by
  obtain ⟨x,hx⟩ := f.toFull.ne
  obtain ⟨h₁,hx'⟩ := f.radial hx
  have hv := radial_size h₁
  obtain ⟨y,hy,hny⟩ := exists_mem_notMem_of_card_lt_card
    (show (Cover.radial x).card<A.card by rw [hv,f.parameters.1];decide)
  obtain ⟨h₂,hy'⟩ := f.radial hy
  have sub (U : Finset G) (hu : U.erase 1⊆A) : U⊆restricted A := by
    intro z hz
    by_cases he : z=1
    · rw [he];exact f.group.one_mem
    exact f.sub (hu (mem_erase.mpr ⟨he,hz⟩))
  have h : Cross (restricted A) (Cover.radial x) (Cover.radial y) :=
    ⟨radial_group h₁,radial_group h₂,hv,radial_size h₂,sub _ hx',sub _ hy',
      fun h => hny (h.symm ▸ radial_self _),f.parameters.2,f.group⟩
  refine ⟨_,_,h,(eq_of_subset_of_card_le ?_ (by rw [h.card,f.parameters.1])).symm⟩
  rw [axes,erase_union_distrib]
  exact union_subset hx' hy'

theorem Edge.classify (f : Edge A) :
    ∃ p∈restricted A, ∃ X Y, Cross (restricted A) X Y ∧ A=translate p (axes X Y) := by
  obtain ⟨hi,-⟩ := abelian_inj f.group f.index
  obtain ⟨c,hc⟩ := f.axis
  obtain ⟨p,hp,hp'⟩ := rooted f.group hi hc.live
  let B := translate p⁻¹ A
  have hs := f.group.inv_mem hp
  have hl : restricted B=restricted A := (move_labels ..).trans
    (f.group.translate_eq (f.group.mul_mem hs hs))
  have hx : B.card=A.card := card_translate ..
  have ht : lost B=lost A := by rw [lost,lost,hl,hx]
  have hh : B⊆restricted B := by
    rw [hl]
    exact image_subset_iff.mpr fun _ ha => f.group.mul_mem hs (f.sub ha)
  have hk : (torsion B).card≤1 := by
    rw [torsion,show B/B=A/A from move_quots ..]
    exact f.quota
  have hm : Full B 1 := ⟨hx.symm ▸ f.large,hh,hl.symm ▸ f.group,hk,f.parity⟩
  have hb : Hollow B := by
    refine ⟨⟨hm,by rw [ht];exact f.depth,by rw [hx,ht,f.size]⟩,?_⟩
    intro x hv
    obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hv
    have hh' : c/y∈A := f.full_pair hc hy
    rw [←hp',div_eq_mul_inv,mul_assoc] at hh'
    apply mem_translate_inv.mpr
    rwa [inv_inv,mul_inv,inv_inv]
  obtain ⟨X,Y,hh,he⟩ := hb.classify
  refine ⟨p,hp,X,Y,hl ▸ hh,?_⟩
  rw [←he,show B=translate p⁻¹ A by rfl,translate_trans,mul_inv_cancel,translate_one]

end Pressure.Cover

end Directions
