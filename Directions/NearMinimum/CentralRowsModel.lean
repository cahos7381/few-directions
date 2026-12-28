module

public import Directions.NearMinimum.DenseRows

/-!
# Parameters on a centered conic and the missing antipode
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

def joint (X : Finset ℂ) := X ∪ X.image (-·)

structure Chart (X : Finset ℂ) (G : Type*) [CommGroup G] extends Duo.Parameters (joint X) G where
  free : AntipodeFree X

structure Focus (P X : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) (D Q : ℕ) : Prop
    extends Stage P X I T D Q where
  center : 0 ∈ P
  nz : 0 ∉ X
  exterior : ∀ x ∈ P, x=0 ∨ x ∈ X

theorem in_joint (hx : x ∈ X) : x ∈ joint X := mem_union_left _ hx
theorem neg_joint (hx : x ∈ X) : -x ∈ joint X := mem_union_right _ (mem_image_of_mem _ hx)

namespace Focus
variable (F₀ : Focus P X I T D Q)
include F₀

theorem free : AntipodeFree X := by
  intro x hx hu
  have h : -x=x := F₀.cfg.gen.fan_injective F₀.center F₀.sub F₀.nz hu hx
    (by simp [fan])
  exact F₀.nz (neg_eq_self.mp h ▸ hx)

theorem card : P.card = X.card+1 := by
  have he : P=insert 0 X := Subset.antisymm (fun x hx => mem_insert.mpr (F₀.exterior _ hx))
    (insert_subset F₀.center F₀.sub)
  rw [he,card_insert_of_notMem F₀.nz]

theorem chart : Nonempty (Chart X ℂˣ) ∨ Nonempty (Chart X ℝˣ) := by
  obtain ⟨f,hf,hx,ho⟩ := F₀.standard
  have hn := ho _ (mem_sdiff.mpr ⟨F₀.center,F₀.nz⟩)
  rcases hf with rfl|rfl|rfl
  · left
    refine ⟨Duo.circle ?_,F₀.free⟩
    intro x h
    rcases mem_union.mp h with h|h
    · exact hx x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [norm_neg]
    exact hx _ hy
  · exact (hn (show (0:ℂ).im=(0:ℂ).re^2 by norm_num)).elim
  right
  refine ⟨Duo.hyper ?_,F₀.free⟩
  intro x h
  rcases mem_union.mp h with h|h
  · exact hx x h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact (hx _ hy).neg

end Focus

end CompleteViews

end Directions
