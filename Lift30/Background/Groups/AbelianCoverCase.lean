module

public import Lift30.Background.Groups.AbelianCoverCompleteness

/-!
# Recovering the group and all assumptions directly from the parameters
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
theorem to_edge (hg : IsFiniteSubgroup H) (ha : A⊆H)
    (hn : 8≤A.card) (he : restricted A=H) (ht : 2*H.card+2*A.card=A.card^2+2) :
    Edge A := by
  subst H
  have hb := budget A
  have hs : A.card=2*lost A+2 := by omega
  have hh : (restricted A).card=2*lost A^2+2*lost A+1 := by
    nlinarith [congrArg (·^2) hs]
  obtain ⟨hi,-⟩ := abelian_inj hg hh
  have hk : (torsion A).card≤1 := by
    have ho (z) (hz : z∈torsion A) : z=1 := by
      obtain ⟨hu,hv⟩ := mem_filter.mp hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hu
      exact hi (hg.div_mem (ha hx) (ha hy)) hg.one_mem (hv.trans (one_mul _).symm)
    exact card_le_one.mpr (fun _ hx _ hy => (ho _ hx).trans (ho _ hy).symm)
  exact ⟨⟨by omega,ha,hg,hk,Or.inl rfl⟩,by omega,hs⟩

theorem equality_iff (hg : IsFiniteSubgroup H) (ha : A⊆H) :
    (8≤A.card ∧ restricted A=H ∧ 2*H.card+2*A.card=A.card^2+2) ↔
    ∃ p∈H, ∃ X Y, Cross H X Y ∧ A=translate p (axes X Y) := by
  constructor
  · rintro ⟨hn,he,ht⟩
    have hh := (to_edge hg ha hn he ht).classify
    rwa [he] at hh
  rintro ⟨p,hp,X,Y,f,rfl⟩
  rw [card_translate,f.card,f.size,f.translated hp]
  exact ⟨le_rfl,rfl,by decide⟩

end Pressure.Cover

end Directions
