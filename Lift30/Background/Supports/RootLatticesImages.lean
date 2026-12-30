module

public import Lift30.Background.Supports.RootLatticesDouble

/-!
# Distinct signed coordinate labels and a full quotient
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover Multiplicative
variable {r p : ℕ} {L : AddSubgroup (Grid r)} {K : Type*} [AddCommGroup K]
  {W : Type*} [AddCommGroup W] {v : Grid r} {i j : Fin r}
theorem Tiling.double_inj (f : Tiling L) (hn : 0<r) :
    Set.InjOn (AddMonoidHom.toMultiplicative (doubleQ L)) (↑(restricted (tips r))) := by
  intro x hx y hy he
  have hx' : residue L x∈residues L := mem_image_of_mem _ hx
  have hy' : residue L y∈residues L := mem_image_of_mem _ hy
  exact f.unique hn hx hy (f.twice hn hx' hy'
    (((double_eq L (toAdd x)).symm.trans he).trans (double_eq L (toAdd y))))

theorem Tiling.tip_inj (f : Tiling L) (hn : 2≤r) :
    Set.InjOn (AddMonoidHom.toMultiplicative (doubleQ L)) (↑(tips r)) :=
  lift_inj _ (by rw [tip_card];omega) (f.double_inj (by omega))

theorem marks_eq (L : AddSubgroup (Grid r)) :
    values (marks L)=(tips r).image (AddMonoidHom.toMultiplicative (doubleQ L)) := by
  rw [←values_eq,weight_marks]

theorem Tiling.signed_card (f : Tiling L) (hn : 2≤r) :
    (values (marks L)).card=2*r := by
  rw [marks_eq,card_image_of_injOn (f.tip_inj hn),tip_card]

theorem Tiling.marks_sub (f : Tiling L) : values (marks L)⊆residues L := by
  rw [marks_eq]
  exact image_subset_iff.mpr fun x _ => f.maps (twice_even (toAdd x))

theorem Tiling.marks_full (f : Tiling L) (hn : 2≤r) :
    restricted (values (marks L))=residues L := by
  rw [marks_eq,mapped _ (f.tip_inj hn)]
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun x _ =>
    f.maps (twice_even (toAdd x))) ?_
  rw [card_image_of_injOn (f.double_inj (by omega)),residues,
    card_image_of_injOn (f.unique (by omega))]

end Shell

end Directions
