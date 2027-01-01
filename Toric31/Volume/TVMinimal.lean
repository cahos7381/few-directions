/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricSharp

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

open Spike
variable {d n m N : ℕ} {B : Finset (Grid d)} {i : Fin d} {x y : Grid d}

theorem dimension_card (h₀ : 0∈B) (hg : AddSubgroup.closure (B : Set (Grid d)) = ⊤) :
    d+1 ≤ B.card := by
  have hh := freiman h₀ hg 0
  simp only [zero_add,one_smul,show 1+d=d+1 by omega,Nat.choose_succ_self_right,
    Nat.choose_self,mul_one] at hh
  omega

theorem standard_image (h₀ : 0∈B) (hb : B.card = d+1) :
    ∃ F : Grid d →+ Grid d, (standard d).image F = B := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (B.erase 0) = d by
    rw [Fintype.card_coe,card_erase_of_mem h₀,hb,Nat.add_sub_cancel])).symm
  let v : Fin d → Grid d := fun i => (e i).val
  let F : Grid d →+ Grid d :=
    { toFun := fun x => ∑ i, x i • v i
      map_zero' := by simp
      map_add' := by intro x y; simp [add_smul,sum_add_distrib] }
  have hu : F ∘ unit = v := by
    funext i
    change (∑ j,unit i j • v j)=v i
    simp [unit,Pi.single_apply,ite_smul]
  have hv : univ.image v = B.erase 0 := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact (e j).property
    intro hy
    exact mem_image.mpr ⟨e.symm ⟨y,hy⟩,mem_univ _,by simp [v]⟩
  exact ⟨F,by rw [standard,image_insert,map_zero,image_image,hu,hv,insert_erase h₀]⟩

theorem minimal_count (h₀ : 0∈B) (hg : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (hb : B.card = d+1) (n : ℕ) : (n • B).card = (n+d).choose d := by
  apply le_antisymm
  · obtain ⟨F,hF⟩ := standard_image h₀ hb
    rw [←hF,←image_nsmul,←Spike.count]
    exact card_image_le
  cases n with
  | zero => simp
  | succ n =>
    have h := freiman h₀ hg n
    simpa [hb] using h

theorem minimal_growth (h₀ : 0∈B) (hg : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (hb : B.card = d+1) :
    Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 (1/(d.factorial:ℝ))) := by
  simp_rw [minimal_count h₀ hg hb]
  exact choose_norm d

end Toric.Volume

end ComplexGap


end Directions.Critical
