module

public import Lift30.Background.Supports.RootLatticesRead

/-!
# The doubled coordinate labels form a centered eight point equality case
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover Multiplicative
variable {L : AddSubgroup (Grid 4)} {K : Type*} [AddCommGroup K]
  {W : Type*} [AddCommGroup W] {i j k : Fin 4}
theorem Tiling.hollow (f : Tiling L) : Hollow (values (marks L)) := by
  have hc := f.signed_card (by decide)
  have hv := f.marks_full (by decide)
  have hh := f.size (by decide)
  have ht := to_edge (f.subgroup (by decide)) f.marks_sub (by rw [hc]) hv
    (by rw [hh,hc];decide)
  refine ⟨ht,?_⟩
  intro x hx
  obtain ⟨⟨i,b⟩,-,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨(i,!b),mem_univ _,?_⟩
  cases b
  · change ofAdd (marks L i)=ofAdd (- -marks L i)
    rw [neg_neg]
  rfl

theorem Tiling.five (f : Tiling L) (i : Fin 4) : 5 • marks L i=0 := by
  obtain ⟨hi,hc⟩ := abelian_inj f.hollow.group f.hollow.index
  have hv : ofAdd (marks L i)∈restricted (values (marks L)) :=
    f.hollow.sub (values_mem ..)
  exact ofAdd.injective (f.hollow.exponent hi hc hv)

def signed (w : Fin 4 → W) (a : Label 4) := ofAdd (if a.2 then w a.1 else -(w a.1))

theorem Tiling.signed_inj (f : Tiling L) : Function.Injective (signed (marks L)) := by
  have hc : (univ.image (signed (marks L))).card=(univ : Finset (Label 4)).card := by
    change (values (marks L)).card=_
    rw [f.signed_card (by decide)]
    simp [Label]
  have hi := card_image_iff.mp hc
  rwa [coe_univ,Set.injOn_univ] at hi

theorem Tiling.agree (f : Tiling L)
    (he : marks L i=marks L j ∨ marks L i= -marks L j) : i=j := by
  rcases he with hh|hh
  · have ht := f.signed_inj (a₁:=(i,true)) (a₂:=(j,true)) (congrArg ofAdd hh)
    exact congrArg Prod.fst ht
  have ht := f.signed_inj (a₁:=(i,true)) (a₂:=(j,false)) (congrArg ofAdd hh)
  exact congrArg Prod.fst ht

end Shell

end Directions
