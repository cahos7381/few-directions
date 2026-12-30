module

public import Lift30.Background.Groups.BeadOrbit

/-!
# Binary words parameterizing all choices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
def word (w : ℂ) (r : ℕ) (U : Finset ℂ) := (Ico 1 r).filter fun i => w^i∈U

theorem word_at (hi : i∈Ico 1 r) : i∈word w r U ↔ w^i∈U :=
  mem_filter.trans (and_iff_right hi)

theorem positive (hw : IsPrimitiveRoot w (2*r)) (hi : i∈Ico 1 r) : w^i∈Rim.forward w r := by
  obtain ⟨hi,hj⟩ := mem_Ico.mp hi
  exact mem_erase.mpr ⟨hw.pow_ne_one_of_pos_of_lt (by omega) (by omega),
    mem_arc.mpr ⟨i,hj,rfl⟩⟩

theorem word_inj (hw : IsPrimitiveRoot w (2*r)) (s : Slice U r) (t : Slice V r)
    (he : word w r U=word w r V) : U=V := by
  have hf := open_choice hw s.width
  have hq : U∩Rim.forward w r=V∩Rim.forward w r := by
    ext x
    rw [mem_inter,mem_inter]
    refine and_congr_left fun h => ?_
    obtain ⟨hn,ht⟩ := mem_erase.mp h
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp ht
    have hi₀ : i≠0 := fun h => hn (by rw [h,pow_zero])
    have hh : i∈Ico 1 r := mem_Ico.mpr ⟨by omega,hi⟩
    rw [←word_at hh,←word_at hh,he]
  rw [←hf.induced s,←hf.induced t,hq]

theorem word_surj (hw : IsPrimitiveRoot w (2*r)) (hr : 0<r) {L : Finset ℕ}
    (hl : L⊆Ico 1 r) : ∃ U, Slice U r ∧ word w r U=L := by
  let T := L.image (w^·)
  have hf := open_choice hw hr
  have ht : T⊆Rim.forward w r := image_subset_iff.mpr fun _ hi => positive hw (hl hi)
  refine ⟨_,hf.select ht,?_⟩
  ext i
  by_cases hi : i∈Ico 1 r
  · rw [word_at hi,show w^i∈Rim.select (Rim.forward w r) T ↔ w^i∈T by
        have hh := hf.back ht
        have hk : w^i∈Rim.select (Rim.forward w r) T∩Rim.forward w r ↔ w^i∈T := by rw [hh]
        rwa [mem_inter,and_iff_left (positive hw hi)] at hk]
    refine ⟨fun h => ?_,mem_image_of_mem _⟩
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    have := (mem_Ico.mp hi).2
    have := (mem_Ico.mp (hl hj)).2
    rwa [←hw.pow_inj (by omega) (by omega) he]
  exact iff_of_false (fun h => hi (mem_filter.mp h).1) (fun h => hi (hl h))

end Turn.Neck

end Directions
