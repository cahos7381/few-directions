/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCProduct

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! A product of frames need only control the projections to the
independent axes. No restriction is imposed in other directions. -/

open IntermediateField
variable {d H n D P : ℕ} {q : ℂ} {v : Fin d → ℂ}

namespace Coordinates

variable (C : Coordinates q v) {B : Finset ℂ}


variable (F : Frame q n D P B)

theorem pack (hB : ∀ x∈B, x∈ℚ⟮q⟯) (S : Finset ℂ) (hs : S⊆boxPoints v B)
    (ht : ∀ x∈S, ∀ y∈S, ∀ i, F.small (C.get i (q^n*(x-y)))) :
    S.card ≤ P^d := by
  let U (i : Fin d) := S.image (C.get i)
  have hu (i : Fin d) : (U i).card ≤ P := by
    apply F.sparse
    · intro b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact C.box_mem hB (hs hx) _
    intro b hb c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    rw [←map_sub,←C.scaled]
    exact ht _ hx _ hy _
  calc
    _ ≤ (Fintype.piFinset U).card := card_le_card_of_injOn (fun x i => C.get i x)
      (fun _ hx => Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hx)
      ((C.box_inj hB).mono hs)
    _ ≤ ∏ _i : Fin d, P := by
      rw [Fintype.card_piFinset]
      exact prod_le_prod fun i _ => hu i
    _ = _ := by simp

def product (hB : ∀ x∈B, x∈ℚ⟮q⟯) :
    Frame q n (D^d) (P^d) (boxPoints v B) where
  small := fun x => ∀ i, F.small (C.get i x)
  large := fun x => ∀ i, F.large (C.get i x)
  zero := fun i => by simpa using F.zero
  neg := fun x hx i => by rw [map_neg];exact F.neg _ (hx i)
  enlarge := fun _ hx i => F.enlarge _ (hx i)
  opposite := fun x hx i => by rw [map_neg];exact F.opposite _ (hx i)
  cover := by
    obtain ⟨f,hf⟩ := F.cover
    let e := Fintype.equivFinOfCardEq (α:=Fin d → Fin D) (n:=D^d) (by simp)
    refine ⟨fun x => e (fun i => f (C.get i x)),?_⟩
    intro x hx y hy he i
    rw [map_sub]
    exact hf _ (hx i) _ (hy i) (congrFun (e.injective he) i)
  control := by
    intro b hb c hc x hx i
    rw [map_sub,map_add]
    exact F.control _ (C.box_mem hB hb i) _ (C.box_mem hB hc i) _
      (by rw [←C.scaled];exact hx i)
  sparse := C.pack F hB

end Coordinates

end LocalSize

end ComplexGap

end Directions.Critical
