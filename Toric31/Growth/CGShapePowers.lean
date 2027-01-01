/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGShapeRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The simplex of a list is the ordinary product set of the underlying generators. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

open scoped Pointwise
open TaperD

local instance (priority := high) : DecidableEq Wulff.Group := fun _ _ => Classical.propDecidable _

variable {D d r n : ℕ} {q : Fin D → ℂˣ} {z : ℂ} {L : Finset ℂ}

def values (q : Fin D → ℂˣ) := univ.image fun i => (q i:ℂ)

theorem mem_values : z∈insert 1 (values q) ↔ z=1 ∨ ∃ i,z=(q i:ℂ) := by
  simp [values,eq_comm]

theorem split (hz : z∈levels q (n+1)) :
    z∈levels q n * insert 1 (values q) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  have h := mem_words.mp ha
  obtain ⟨i,_,hi⟩ := (sum_pos_iff_of_nonneg (fun i _ => Nat.zero_le (a i))).mp
    (show 0<∑ i,a i by omega)
  have hw : a-unit i∈words D n := by
    have he := sum_unit (a-unit i) i
    rw [peel hi,h] at he
    exact mem_words.mpr (Nat.add_right_cancel he.symm)
  have hs : scalar (generators q i)∈insert 1 (values q) := by
    apply mem_values.mpr
    cases i using Fin.cases with
    | zero => exact Or.inl (by simp [scalar,generators])
    | succ j => exact Or.inr ⟨j,by simp [scalar,generators]⟩
  refine Finset.mem_mul.mpr ⟨_,mem_image_of_mem scalar (mem_image_of_mem (TaperD.value (generators q)) hw),
    _,hs,?_⟩
  change scalar (TaperD.value (generators q) (a-unit i)+generators q i)=_
  rw [←value_unit,peel hi]

theorem levels_eq (q : Fin D → ℂˣ) (n : ℕ) :
    levels q n=(insert 1 (values q))^n := by
  induction n with
  | zero => simp [levels,piece_zero,scalar,Finset.singleton_one]
  | succ n ih =>
    rw [pow_succ,←ih]
    apply Subset.antisymm (fun _ h => split h)
    intro z hz
    obtain ⟨u,hu,y,hy,rfl⟩ := Finset.mem_mul.mp hz
    rw [mul_comm]
    exact step (mem_values.mp hy) hu

theorem monomial (hz : z∈levels q n) : ∃ a, z=power q a := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  refine ⟨fun i => a i.succ,?_⟩
  simp only [scalar,TaperD.value,Fin.sum_univ_succ,generators,Fin.cons_zero,smul_zero,zero_add,
    Fin.cons_succ,toMul_sum,toMul_nsmul,toMul_ofMul,Units.coe_prod,Units.val_pow_eq_pow_val,power]

theorem listing (hL : ∀ x∈L,x≠0) : ∃ q : Fin L.card → ℂˣ, values q=L := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
  let q := fun i => Units.mk0 (e i).val (hL _ (e i).property)
  refine ⟨q,?_⟩
  ext z
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (e i).property
  intro h
  obtain ⟨i,hi⟩ := e.surjective ⟨z,h⟩
  exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

def Words (L : Finset ℂ) (v : Fin r → ℂ) : Set ℂ :=
  {x | ∃ i : Fin r, ∃ n : ℕ, ∃ u∈(insert 1 L)^n, x=u*v i}

theorem words_eq (q : Fin D → ℂˣ) (v : Fin r → ℂ) :
    Words (values q) v = Wulff.letters q v := by
  ext x
  constructor
  · rintro ⟨i,n,u,hu,rfl⟩
    rw [←levels_eq] at hu
    obtain ⟨a,ha⟩ := monomial hu
    exact ⟨i,a,by rw [ha]⟩
  rintro ⟨i,a,rfl⟩
  exact ⟨i,∑ j,a j,_,by rw [←levels_eq];exact power_mem q le_rfl,rfl⟩

end Shape

end ComplexGap

end Directions.Critical
