/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Cube.CubeBound

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Cube

/-! A configuration labels the translates of a given finite set.
A toggle changes a sum by just one signed increment. -/

open Real

variable {ι : Type} {A : Finset ℂ} {e : ℕ}
variable [Fintype ι] (A : Finset ℂ) (v : ι → ℂ)


def word (b : ι → Bool) := ∑ i, if b i then v i else 0
def total := (univ : Finset (ι → Bool)).biUnion fun b => A.image fun x => x + word v b
def cloud (z : ℂ) := univ.filter fun b => z-word v b ∈ A

theorem in_cloud (z : ℂ) (b : ι → Bool) : b∈cloud A v z ↔ z-word v b ∈ A := by
  simp [cloud]

theorem toggle_sum (b : ι → Bool) (i : ι) :
    word v b - word v (toggle i b) = if b i then v i else -(v i) := by
  let f := fun b : ι → Bool => fun j => if b j then v j else 0
  have h : ∑ j∈univ.erase i, f b j = ∑ j∈univ.erase i, f (toggle i b) j := by
    refine sum_congr rfl fun j hj => ?_
    simp [f,toggle,(mem_erase.mp hj).1]
  change (∑ j, f b j) - ∑ j, f (toggle i b) j = _
  rw [←sum_erase_add _ (f b) (mem_univ i),←sum_erase_add _ (f (toggle i b)) (mem_univ i),
    h,add_sub_add_left_eq_sub]
  cases hb : b i <;> simp [f,toggle,hb]

theorem column (b : ι → Bool) :
    ((total A v).filter fun z => b∈cloud A v z).card = A.card := by
  have h : (total A v).filter (fun z => b∈cloud A v z) = A.image (· + word v b) := by
    ext z
    constructor
    · intro hz
      exact mem_image.mpr ⟨_,(in_cloud _ _ _ _).mp (mem_filter.mp hz).2,sub_add_cancel ..⟩
    intro hz
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,mem_univ b,hz⟩,?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa [in_cloud] using hx
  rw [h,card_image_of_injective _ (fun _ _ he => add_right_cancel he)]

theorem cloud_sum :
    ∑ z∈total A v, (cloud A v z).card = 2^Fintype.card ι * A.card := by
  calc
    _ = ∑ b : ι → Bool, ((total A v).filter fun z => b∈cloud A v z).card := by
      simp only [cloud,card_filter,mem_filter,mem_univ,true_and]
      rw [sum_comm]
    _ = _ := by simp [column]

end Cube

end ComplexGap

end Directions.Critical
