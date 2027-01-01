/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Incidence.MISeed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Label IntermediateField Shape Toric.Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid (d+1))} {u x y τ : ℂ}
variable {q : Fin d → ℂ} {L U : Finset ℂ}
variable {d' f' : ℕ} {q' : Fin d' → ℂ} {B' : Finset (Grid (d'+1))} {u' : ℂ}

namespace Incidence

open Toric.Basis Toric.Volume
variable {keep : Prop}

theorem insert_phase (h : Axes u q) (hf : 0<f)
    (hb : standard (d+1) ⊆ B) (hr : B.card≤n) (hu : n≤f*B.card)
    (he : n=B.card → f=1) : Filled u q f B n keep := by
  let τ := Complex.exp (2*Real.pi*Complex.I/f)
  have hp : IsPrimitiveRoot τ f := Complex.isPrimitiveRoot_exp _ hf.ne'
  let U := insert τ (B.image (mono (Fin.cons u q)))
  apply fill (U:=U) h hf hb hu
  · by_cases h : n=B.card
    · have hτ := hp.pow_eq_one
      rw [he h,pow_one] at hτ
      have hmem : τ∈B.image (mono (Fin.cons u q)) :=
        mem_image.mpr ⟨0,hb Toric.Spike.zero,(mono_zero _).trans hτ.symm⟩
      unfold U
      rw [insert_eq_of_mem hmem]
      exact card_image_le.trans hr
    exact (card_insert_le ..).trans
      ((Nat.add_le_add_right card_image_le 1).trans (by omega))
  · intro _
    exact mem_insert_of_mem (mem_image.mpr ⟨_,hb Toric.Spike.zero,mono_zero _⟩)
  · intro i
    exact mem_insert_of_mem (mem_image.mpr ⟨_,hb (step i),mono_at_unit _ i⟩)
  · apply insert_subset _ (pure_in hf)
    exact Finset.mem_mul.mpr ⟨τ,(phase_iff hf).mpr hp.pow_eq_one,1,
      mem_image.mpr ⟨_,hb Toric.Spike.zero,mono_zero _⟩,mul_one _⟩
  · intro b hx
    exact ⟨_,mem_insert_of_mem (mem_image_of_mem _ hx),1,one_pow f,(one_mul _).symm⟩
  intro L hl _
  exact all_phases hf hp (gen (hl (mem_insert_self ..)))

theorem replace_phase (h : Axes u q) (hf : 0<f)
    (hb : standard (d+1) ⊆ B) (hr : B.card≤n) (hu : n≤f*B.card)
    {w : Grid (d+1)} (hw : w∈B) (hne : keep → w≠0)
    (he : ∀ i,w≠unit i) : Filled u q f B n keep := by
  let τ := Complex.exp (2*Real.pi*Complex.I/f)
  have hp : IsPrimitiveRoot τ f := Complex.isPrimitiveRoot_exp _ hf.ne'
  let z := τ * mono (Fin.cons u q) w
  let U := insert z ((B.erase w).image (mono (Fin.cons u q)))
  apply fill (U:=U) h hf hb hu
  · apply (card_insert_le z _).trans
    apply (Nat.add_le_add_right card_image_le 1).trans
    rw [card_erase_of_mem hw]
    have hp := card_pos.mpr ⟨w,hw⟩
    omega
  · intro hk
    exact mem_insert_of_mem (mem_image.mpr
      ⟨0,mem_erase.mpr ⟨(hne hk).symm,hb Toric.Spike.zero⟩,mono_zero _⟩)
  · intro i
    exact mem_insert_of_mem (mem_image.mpr
      ⟨unit i,mem_erase.mpr ⟨(he i).symm,hb (step i)⟩,mono_at_unit _ i⟩)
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
  have hz := gen (hl (mem_insert_self ..))
  have hh := mul_mem hz (Toric.Basis.inv_mem (mono_mem hg w))
  rwa [show z=τ*mono (Fin.cons u q) w from rfl,mul_assoc,
    mul_inv_cancel₀ ((h.complete hf hb).mono_nonzero w),mul_one] at hh

end Incidence

end Mixed

end ComplexGap


end Directions.Critical
