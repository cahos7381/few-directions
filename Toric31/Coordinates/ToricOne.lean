/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricFactors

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

theorem rational_rank (h : Base T p z) (hn : ¬Flat T)
    (hx : ∀ w∈T,w.1∈scalars (ratios T p)) : rank T p z=1 := by
  let K := scalars (ratios T p)
  have ha (w : Point) (hw : w∈T) : (chart p w).1∈K :=
    subset_adjoin _ _ (mem_image_of_mem (fun w : Point => p.2/w.2) hw)
  have hb (w : Point) (hw : w∈T) : (chart p w).2∈K :=
    sub_mem (hx p h.first) (mul_mem (hx w hw) (ha w hw))
  have hu : Submodule.span K (samples T p z : Set ℂ) ≤
      Submodule.span K ({1} : Set ℂ) := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    have hm : twist p z w ∈ K :=
      sub_mem (mul_mem (sub_mem (ha _ h.second) (one_mem K)) (hb w hw))
        (mul_mem (sub_mem (ha w hw) (one_mem K)) (hb _ h.second))
    exact Submodule.mem_span_singleton.mpr ⟨⟨_,hm⟩,mul_one _⟩
  exact le_antisymm ((Submodule.finrank_mono hu).trans_eq
    (finrank_span_singleton (one_ne_zero : (1:ℂ)≠0))) (positive h hn)

theorem row_rank (h : Base (Examples.template U m) p z) (hn : ¬Flat (Examples.template U m)) :
    rank (Examples.template U m) p z=1 := by
  apply rational_rank h hn
  intro w hw
  rcases mem_union.mp hw with hw|hw
  · obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    exact zero_mem _
  obtain ⟨j,_,rfl⟩ := mem_image.mp hw
  exact add_mem (IntermediateField.natCast_mem _ _) (one_mem _)

theorem spike_real (hi : ∀ i,(q i).im=0) (hp : ∀ i,0<(q i).re) (i : Fin d) (D : ℕ) :
    (∀ u∈spike_factors q i D, u.im=0) ∧ (∀ u∈spike_factors q i D, 0<u.re) := by
  have h : q i ^ D = ((q i).re^D : ℝ) := by
    rw [Complex.ofReal_pow,show ((q i).re:ℂ)=q i by exact Complex.ext rfl (hi i).symm]
  simp only [spike_factors,forall_mem_insert,h,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨⟨trivial,Examples.factors_real hi⟩,pow_pos (hp _) _,Examples.factors_pos hp⟩


end Toric

end ComplexGap

end Directions.Critical
