/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.TBGenerate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label Shape
open scoped Pointwise

variable {d n m f : ℕ} {L : Finset ℂ} {g q : Fin d → ℂ}

/-- A pure multiplier group admits a basis in the group itself, and the
exponents of the original multipliers generate the entire coordinate lattice. -/
theorem coordinates (h1 : 1∈L) (hL : ∀ x∈L,x≠0) (hi : AlgebraicIndependent ℚ g)
    (hr : ∀ i,g i∈L) (hp : ∀ x∈L,GrowthTypes.Tied g x) :
    ∃ (q : Fin d → ℂ) (f : ℕ) (B : Finset (Grid d)), Coordinates L q f B := by
  obtain ⟨m,hm,hpow⟩ := GrowthTypes.common_power hp
  obtain ⟨q,hq,hgen,hb⟩ := Basis.basis hi hr hm
  obtain ⟨f,hf,hroot,hft⟩ := Basis.phases L hm
  have hl (x : L) : ∃ b : Grid d, x.val ^ m = (mono q b)^m := by
    obtain ⟨a,ha⟩ := hpow _ x.property
    obtain ⟨b,h⟩ := hb a ⟨x.val,Basis.gen x.property,ha⟩
    exact ⟨b,ha.trans h.symm⟩
  choose u hu using hl
  let B := L.attach.image u
  have hB (x : ℂ) (hx : x∈L) : ∃ b∈B, x^m = (mono q b)^m :=
    ⟨u ⟨x,hx⟩,mem_image_of_mem _ (mem_attach _ _),hu ⟨x,hx⟩⟩
  refine ⟨q,f,B,hL,hq,hgen,hf,hroot,?_,Basis.generate hq hgen hm hB,?_,?_⟩
  · obtain ⟨b,hmem,he⟩ := hB 1 h1
    rw [←Basis.mono_zero q] at he
    exact Basis.unique hq hm he ▸ hmem
  · intro x hx
    obtain ⟨b,hmem,he⟩ := hB _ hx
    exact ⟨b,hmem,Basis.root_factor hq hgen hft hx he⟩
  intro b hmem
  obtain ⟨x,_,rfl⟩ := mem_image.mp hmem
  exact ⟨x.val,x.property,Basis.root_factor hq hgen hft x.property (hu x)⟩

end Toric

end ComplexGap


end Directions.Critical
