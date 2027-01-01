/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricQuantized
public import Toric31.Volume.ToricSpike

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
variable {L : Finset ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}


open Fibres Levels
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {k r : ℕ} {v : Fin r → ℂ} {κ a : ℝ}

open Real Label.General
open scoped Pointwise Topology
variable {g : Fin d → ℂ}

open GrowthTypes
variable {s D : ℕ} {b : Bool}

open IntermediateField
variable {U : Finset ℂ} {i : Fin d} {m n : ℕ}

theorem free_coordinates (hi : AlgebraicIndependent ℚ q) (hz : 0∈B)
    (hb : ∀ i, Label.unit i∈B) : Coordinates (B.image (mono q)) q 1 B := by
  have hf : ∀ i, q i∈Shape.generated (B.image (mono q)) :=
    fun i => Basis.gen (mem_image.mpr ⟨_,hb i,Basis.mono_unit hi i⟩)
  refine ⟨?_,hi,hf,zero_lt_one,?_,hz,Basis.generate hi hf zero_lt_one ?_,?_,?_⟩
  · intro x hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    exact Label.mono_ne hi _
  · intro x hx
    rw [pow_one] at hx
    rw [hx]
    exact one_mem _
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact ⟨b,hb,rfl⟩
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact ⟨b,hb,1,one_pow _,(one_mul _).symm⟩
  exact fun b hb => ⟨_,mem_image_of_mem _ hb,1,one_pow _,(one_mul _).symm⟩

def spike_factors (q : Fin d → ℂ) (i : Fin d) (D : ℕ) := insert (q i^D) (Examples.factors q)

theorem spike_image (hi : AlgebraicIndependent ℚ q) (i : Fin d) (D : ℕ) :
    (spike i D).image (mono q) = insert 1 (spike_factors q i D) := by
  rw [spike,image_insert,image_insert,Basis.mono_zero,Basis.mono_nsmul,
    Basis.mono_unit hi,image_image,show (mono q ∘ Label.unit) = q from
      funext (Basis.mono_unit hi)]
  exact insert_comm ..

theorem spike_coordinates (hi : AlgebraicIndependent ℚ q) (i : Fin d) (D : ℕ) :
    Coordinates (insert 1 (spike_factors q i D)) q 1 (spike i D) := by
  rw [←spike_image hi i D]
  exact free_coordinates hi (mem_insert_of_mem Spike.zero)
    (fun j => mem_insert_of_mem (Spike.step j))

theorem row_ratios (U : Finset ℂ) (hm : 0<m) :
    ratios (Examples.template U m) (Examples.row 0) = insert 1 U := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_insert.mpr (Examples.ratios U m z hz)
  intro hx
  rcases mem_insert.mp hx with rfl|hx
  · exact mem_image.mpr ⟨_,Examples.mem_row U hm,by simp [Examples.row]⟩
  exact mem_image.mpr (Examples.realizes hx m)


end Toric

end ComplexGap

end Directions.Critical
