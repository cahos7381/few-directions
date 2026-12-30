module

public import Addenda.Angles.Grid28Centre

/-!
# The exact grid multiplicity at every admissible deletion level
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace LatticeGrid

variable {A V U B : Finset ℂ} {q j : ℕ}

theorem unmark (ht : UnitSet T) (ho : Odd T.card) (hh : 0<h) (hn : 7≤n) :
    (centred T h n).card=
      (children ((catalogue T).filter (fun X => CentralTest X h)) h (n-1)).card := by
  let C := (catalogue T).filter fun X => CentralTest X h
  let D := C.biUnion fun X => (Phase.lift h X).powersetCard (n-1)
  let f := fun P : Finset ℂ => affineClass (insert 0 P)
  have he : centred T h n=D.image f := by
    ext W
    simp only [centred,D,C,f,mem_image,mem_biUnion]
    aesop
  have hf : children C h (n-1)=D.image affineClass := by
    ext W
    simp only [children,D,sampleClasses,mem_image,mem_biUnion]
    aesop
  have hv (P : Finset ℂ) (hp : P∈D) : UnitSet P ∧ P.card=n-1 := by
    obtain ⟨X,hx,hp⟩ := mem_biUnion.mp hp
    have hu := ((in_catalogue ht ho).mp (mem_filter.mp hx).1).unit
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
    exact ⟨fun _ h => hu.lifted hh _ (hs h),hc⟩
  rw [he,hf]
  refine card_image_eq_of_fibers ?_
  intro P hp Q hq
  exact centre_iff (hv P hp).1 (hv Q hq).1 (by have := (hv P hp).2;omega)

theorem centre_parents (hk : 0<k) (hd : d^k= -1) :
    ((catalogue (hole k d)).filter (fun X => CentralTest X h))=
      (if Even k ∧ Odd h then parents k d true else ∅) := by
  have hp : 0<k := by omega
  ext X
  rw [mem_filter]
  split
  next hc =>
    simp only [parents,mem_filter,iff_true]
    refine and_congr_right fun hx => ⟨fun s => s.2.1,?_⟩
    intro hf
    exact ⟨hc.2,hf,((mem_one_hole hp hd).mp hx).1.covered (by obtain ⟨i,hi⟩ := hc.1;omega) hc.1 hf⟩
  next hc =>
    simp only [notMem_empty,iff_false]
    rintro ⟨hx,hX⟩
    obtain ⟨s,hr⟩ := (mem_one_hole hp hd).mp hx
    have f := (solution_hole hp hd).mpr ⟨s,hr⟩
    have he := f.central (hole_rigid hp s.omitted) hX
    rw [s.size] at he
    exact hc ⟨he.1,he.2.1⟩

def gridCount (k h n : ℕ) :=
  circleCount k h n + if Even k ∧ Odd h then axisCount k h (n-1) else 0

theorem grid_formula (hk : 0<k) (hh : 0<h) (hl : n≤k*h+1)
    (hn : large n (2*k-1)) (hw : (2*k-1)*h+7≤2*n) :
    (realizations (grid k h) n).ncard=gridCount k h n := by
  have hp : 0<k := by omega
  have hm : 7≤n := by have := hn.1;omega
  have hs : 5≤h := by
    have hx := Nat.mul_le_mul_left 2 hl
    rw [mul_add,mul_one] at hx
    rw [Nat.sub_mul,one_mul,mul_assoc] at hw
    omega
  have he : 5≤k*h := by omega
  have hd := Phase.target_pow hp
  obtain ⟨ht,hr,hc⟩ := standard_info hp
  have ho : Odd (standard k).card := ⟨k-1,by omega⟩
  rw [grid_realizations hp hh,fibre_list ht hr ho hh (by rwa [show (standard k).card=2*k-1 by omega])
    (by rwa [show (standard k).card=2*k-1 by omega]),Set.ncard_coe_finset,
    card_union_of_disjoint (separated ht ho hh (by omega)),unmark ht ho hh hm,
    standard,circle_size hp hd hs (by omega) he (by omega),gridCount,centre_parents hk hd]
  split
  next _ => rw [axis_size hp hd hs (by omega) he (by omega)]
  simp [children]

end LatticeGrid

end Bands
end Directions
