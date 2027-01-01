/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVFill

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Shape Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid d)} {i : Fin d}
variable {q p : Fin d → ℂ} {x y τ : ℂ} {L U : Finset ℂ}

theorem build_small (hi : AlgebraicIndependent ℚ q) (hf : 0<f)
    (hb : standard d ⊆ B) (hr : B.card≤n)
    (hu : n≤f*B.card) (he : n=B.card → f=1) : Filled q f B n := by
  let τ := Complex.exp (2*Real.pi*Complex.I/f)
  have hp : IsPrimitiveRoot τ f := Complex.isPrimitiveRoot_exp _ hf.ne'
  let U := insert τ (B.image (mono q))
  apply Seed.fill (B:=B) (q:=q) (f:=f) (n:=n)
    ⟨U,?_,?_,?_,?_,?_⟩ hi hf hb hu
  · by_cases h : n=B.card
    · have hτ := hp.pow_eq_one
      rw [he h,pow_one] at hτ
      have hmem : τ∈B.image (mono q) :=
        mem_image.mpr ⟨0,hb Spike.zero,(Basis.mono_zero _).trans hτ.symm⟩
      rw [show U=B.image (mono q) from insert_eq_of_mem hmem]
      exact card_image_le.trans hr
    apply (card_insert_le ..).trans
    exact (Nat.add_le_add_right card_image_le 1).trans (by omega)
  · exact (image_subset_image hb).trans (subset_insert ..)
  · apply insert_subset _ (pure_in hf)
    have hmem : 1∈B.image (mono q) := mem_image.mpr ⟨0,hb Spike.zero,Basis.mono_zero _⟩
    exact Finset.mem_mul.mpr ⟨τ,(phase_iff hf).mpr hp.pow_eq_one,1,hmem,mul_one _⟩
  · intro b hx
    exact ⟨_,mem_insert_of_mem (mem_image_of_mem _ hx),1,one_pow f,(one_mul _).symm⟩
  intro L hl _
  exact all_phases hf hp (Basis.gen (hl (mem_insert_self ..)))

theorem build_large (hi : AlgebraicIndependent ℚ q) (hf : 0<f)
    (hb : standard d ⊆ B) (hr : B.card≤n) (hu : n≤f*B.card)
    {w : Grid d} (hw : w∈B) (he : w∉standard d) : Filled q f B n := by
  let τ := Complex.exp (2*Real.pi*Complex.I/f)
  have hp : IsPrimitiveRoot τ f := Complex.isPrimitiveRoot_exp _ hf.ne'
  let z := τ * mono q w
  let U := insert z ((B.erase w).image (mono q))
  apply Seed.fill (B:=B) (q:=q) (f:=f) (n:=n)
    ⟨U,?_,?_,?_,?_,?_⟩ hi hf hb hu
  · apply (card_insert_le z _).trans
    apply (Nat.add_le_add_right card_image_le 1).trans
    rw [card_erase_of_mem hw]
    have hp := card_pos.mpr ⟨w,hw⟩
    omega
  · apply Subset.trans _ (subset_insert ..)
    apply image_subset_image
    intro a ha
    exact mem_erase.mpr ⟨fun h => he (h ▸ ha),hb ha⟩
  · apply insert_subset
    · exact Finset.mem_mul.mpr
        ⟨τ,(phase_iff hf).mpr hp.pow_eq_one,_,mem_image_of_mem _ hw,rfl⟩
    exact (image_subset_image (erase_subset _ _)).trans (pure_in hf)
  · intro b hx
    by_cases heq : b=w
    · subst b
      exact ⟨z,mem_insert_self ..,τ,hp.pow_eq_one,rfl⟩
    exact ⟨_,mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨heq,hx⟩)),
      1,one_pow f,(one_mul _).symm⟩
  intro L hl hg
  apply all_phases hf hp
  have hz := Basis.gen (hl (mem_insert_self ..))
  have hh := mul_mem hz (Basis.inv_mem (Basis.mono_mem hg w))
  rwa [show z=τ*mono q w from rfl,mul_assoc,mul_inv_cancel₀ (mono_nonzero hi w),mul_one] at hh

end Toric.Volume

end ComplexGap


end Directions.Critical
