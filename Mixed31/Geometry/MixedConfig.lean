/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedSharpExact
public import Toric31.Coordinates.ToricFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Real Label
open scoped Pointwise Topology
variable {d r b k e C L : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ} {a κ ρ : ℝ}

open Two
variable {u x : ℂ} {S : Finset Chart} {W : Finset ℂ} {w : ℕ}

open Fibres Levels IntermediateField
variable {T : Finset Point} {p z : Point}

def axes (u : ℂ) (q : Fin d → ℂ) : Fin (d+1) → ℂ := Fin.cons u q

structure Configuration (T : Finset Point) (p z : Point) (u : ℂ) (q : Fin d → ℂ) : Prop
    extends Base T p z where
  realized : ∀ i, ∃ w∈T,p.2/w.2=axes u q i
  supported : ∀ w∈T,p.2/w.2=1 ∨ ∃ i,p.2/w.2=axes u q i

namespace Configuration

variable (h : Configuration T p z u q)
include h

theorem ax_ne (i : Fin (d+1)) : axes u q i ≠ 0 := by
  obtain ⟨w,hw,he⟩ := h.realized i
  rw [←he]
  exact div_ne_zero (h.ext _ h.first) (h.ext _ hw)

theorem scalar_eq : Toric.scalars (Toric.ratios T p) = Label.field (axes u q) := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    rcases h.supported w hw with he|⟨i,he⟩
    · rw [he];exact one_mem _
    rw [he]
    exact subset_adjoin _ _ ⟨i,rfl⟩
  apply adjoin_le_iff.mpr
  rintro x ⟨i,rfl⟩
  obtain ⟨w,hw,he⟩ := h.realized i
  exact subset_adjoin _ _ (mem_image.mpr ⟨w,hw,he⟩)

theorem rank_eq : Toric.rank T p z = Free.rank T p z (axes u q) := by
  unfold Toric.rank Free.rank
  rw [h.scalar_eq]

theorem allowed_axes :
    Wulff.Allowed (Levels.family T p z) (fun i => Units.mk0 _ (h.ax_ne i)) := by
  intro g hg
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
  exact h.supported w hw

theorem generators :
    ∃ v : Fin (Toric.rank T p z) → ℂ, ∀ g ∈ Levels.family T p z,
      g.2 ∈ Submodule.span ℤ (Wulff.letters (fun i => Units.mk0 _ (h.ax_ne i)) v) := by
  rw [h.rank_eq]
  exact Free.generators T p z (axes u q)

theorem base_mem (A : Finset ℂ) : A⊆Inactive.images A T p := by
  intro x hx
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem (chart p) h.first,
    mem_image.mpr ⟨_,hx,by simp [chart,act,div_self (h.ext _ h.first)]⟩⟩

theorem into :
    ∃ off : Fin (d+1) → ℂ, ∀ (A : Finset ℂ) i,
      A.image (fun x => axes u q i*x+off i) ⊆ Inactive.images A T p := by
  choose w hw he using h.realized
  refine ⟨fun i => (chart p (w i)).2,?_⟩
  intro A i y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem (chart p) (hw i),
    mem_image.mpr ⟨_,hx,by simp [chart,act,he]⟩⟩

end Configuration


end Mixed

end ComplexGap

end Directions.Critical
