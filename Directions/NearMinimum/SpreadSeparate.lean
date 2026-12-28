module

public import Directions.NearMinimum.SpreadFrame

/-!
# Simultaneous choice of finite coordinate charts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}


theorem separate (d : ℕ → Shape) (hd : Set.InjOn d ↑I) (M : Finset ℂ) :
    ∃ w μ, Set.InjOn (fun i => (shift w μ (d i)).t) ↑I ∧ ∀ p ∈ M, regular μ p := by
  let f : ℕ → ℂ := fun i => ⟨(d i).t,(d i).u⟩
  obtain ⟨w,hw⟩ := finite_tilt (I.image f)
  let g : ℕ → ℂ := fun i => ⟨(d i).t+w*(d i).u,(d i).v⟩
  let h : ℂ → ℂ := fun p => ⟨1,p.im⟩
  let Z := insert (0:ℂ) (I.image g ∪ M.image h)
  obtain ⟨μ,hμ⟩ := finite_tilt Z
  refine ⟨w,μ,?_,?_⟩
  · have hi : ∀ i ∈ I, g i ∈ Z := fun i hi => mem_insert_of_mem
      (mem_union_left _ (mem_image_of_mem _ hi))
    intro i hm j hn he
    have hg := hμ (hi _ hm) (hi _ hn) (congrArg Neg.neg he)
    have hf := hw (mem_image_of_mem f hm) (mem_image_of_mem f hn)
      (congrArg (fun p : ℂ => -p.re) hg)
    apply hd hm hn
    obtain ⟨ht,hu⟩ := Complex.ext_iff.mp hf
    have hv := congrArg Complex.im hg
    simp only [f] at ht hu
    simp only [g] at hv
    cases ha : d i
    cases hb : d j
    rw [ha,hb] at ht hu hv
    simp_all only
  intro p hp he
  have heq : tilt μ (h p) = tilt μ 0 := by simp [tilt,h,he]
  have he' := hμ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem h hp)))
    (mem_insert_self _ _) heq
  simpa [h] using congrArg Complex.re he'

end Spread

end Views

end Directions
