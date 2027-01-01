/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCProject

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Independence supplies coordinates for every point of a digit product. -/

open IntermediateField
variable {d H n D P : ℕ} {q : ℂ} {v : Fin d → ℂ}

namespace Coordinates

variable (C : Coordinates q v) {B : Finset ℂ}


theorem isolate (hB : ∀ x∈B, x∈ℚ⟮q⟯) {b : Fin d → ℂ} (hb : ∀ i, b i∈B) (j : Fin d) :
    C.get j (∑ i, b i * v i) = b j := by
  rw [map_sum,sum_eq_single j]
  · rw [C.scalar _ (hB _ (hb j)),C.basis,ite_eq_left rfl,mul_one]
  · intro i _ hi
    rw [C.scalar _ (hB _ (hb i)),C.basis,ite_eq_right (Ne.symm hi),mul_zero]
  simp

theorem box_mem (hB : ∀ x∈B, x∈ℚ⟮q⟯) {x : ℂ} (hx : x∈boxPoints v B) (i : Fin d) :
    C.get i x∈B := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  rw [C.isolate hB (Fintype.mem_piFinset.mp hb)]
  exact Fintype.mem_piFinset.mp hb i

theorem box_inj (hB : ∀ x∈B, x∈ℚ⟮q⟯) :
    Set.InjOn (fun x i => C.get i x) (↑(boxPoints v B)) := by
  intro x hx y hy h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  refine sum_congr rfl fun i _ => congrArg (· * v i) ?_
  exact (C.isolate hB (Fintype.mem_piFinset.mp hb) i).symm.trans
    ((congrFun h i).trans (C.isolate hB (Fintype.mem_piFinset.mp hc) i))

include C in
theorem box_count (hB : ∀ x∈B, x∈ℚ⟮q⟯) :
    (boxPoints v B).card = B.card^d := by
  let U := Fintype.piFinset (fun _ : Fin d => B)
  have hi : Set.InjOn (fun b : Fin d → ℂ => ∑ i, b i * v i) (↑U) := by
    intro b hb c hc h
    funext i
    exact (C.isolate hB (Fintype.mem_piFinset.mp hb) i).symm.trans
      ((congrArg (C.get i) h).trans (C.isolate hB (Fintype.mem_piFinset.mp hc) i))
  rw [boxPoints,card_image_of_injOn hi,Fintype.card_piFinset]
  simp

theorem scaled (i : Fin d) (n : ℕ) (x : ℂ) :
    C.get i (q^n*x) = q^n*C.get i x :=
  C.scalar _ (pow_mem (mem_adjoin_simple_self _ _) _) _

end Coordinates

end LocalSize

end ComplexGap

end Directions.Critical
