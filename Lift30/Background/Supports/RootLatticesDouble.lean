module

public import Lift30.Background.Results.JamisonRootShell

/-!
# Recover the subgroup by doubling integer vectors before taking residues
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
def doubleQ (L : AddSubgroup (Grid r)) : Grid r →+ (Grid r ⧸ L) where
  toFun v := QuotientAddGroup.mk' L (v+v)
  map_zero' := by simp
  map_add' v u := by simp [add_add_add_comm]

def marks (L : AddSubgroup (Grid r)) (i : Fin r) := doubleQ L (unitVec i true)

theorem weight_eq (g : Grid r →+ K) : weight (fun i => g (unitVec i true))=g := by
  apply AddMonoidHom.ext
  intro v
  change (∑ i, v i • g (unitVec i true))=g v
  simp_rw [←map_zsmul]
  rw [←map_sum]
  congr 1
  ext i
  simp [unitVec,Pi.single_apply,sign,apply_ite]

theorem weight_marks (L : AddSubgroup (Grid r)) : weight (marks L)=doubleQ L :=
  weight_eq _

theorem twice_even (v : Grid r) : v+v∈evenGrid r := by
  rw [even_iff]
  simp only [Pi.add_apply,sum_add_distrib]
  rw [←two_mul]
  exact dvd_mul_right ..

theorem double_eq (L : AddSubgroup (Grid r)) (v : Grid r) :
    ofAdd (doubleQ L v)=residue L (ofAdd v)*residue L (ofAdd v) :=
  (map_mul (residue L) (ofAdd v) (ofAdd v))

theorem Tiling.size (f : Tiling L) (hn : 0<r) :
    (residues L).card=1+2*r*(r-1) := by
  rw [residues,card_image_of_injOn (f.unique hn),←tile_size hn,tile,
    card_image_of_injective _ toAdd.injective]

theorem Tiling.twice (f : Tiling L) (hn : 0<r) :
    Set.InjOn (fun x : Multiplicative (Grid r ⧸ L) => x*x) (↑(residues L)) := by
  have ho : Odd (residues L).card := by
    rw [f.size hn]
    exact ⟨r*(r-1),by ring⟩
  simpa only [sq] using subgroup_inj (f.subgroup hn) (Nat.coprime_two_left.mpr ho)

theorem Tiling.lattice (f : Tiling L) (hn : 0<r) : L=Shell.lattice (marks L) := by
  ext v
  change v∈L ↔ v∈evenGrid r ∧ weight (marks L) v=0
  rw [weight_marks]
  constructor
  · intro hv
    exact ⟨f.sub hv,QuotientAddGroup.eq_zero_iff _ |>.mpr (L.add_mem hv hv)⟩
  rintro ⟨hv,he⟩
  have hh : residue L (ofAdd v)=1 := f.twice hn (f.maps hv) (f.subgroup hn).one_mem
    ((double_eq L v).symm.trans (by rw [he];exact (one_mul _).symm))
  exact (QuotientAddGroup.eq_zero_iff _).mp (ofAdd.injective hh)

end Shell

end Directions
