/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricLinear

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

open IntermediateField Label.General
variable {τ ζ x : ℂ}

def lifted (v : Fin r → ℂ) (f : ℕ) (ζ : ℂ) (i : Fin (r*f.totient)) : ℂ :=
  let j : Fin r × Fin f.totient := finProdFinEquiv.symm i
  ζ^j.2.val * v j.1

theorem Coordinates.linear (h : Coordinates L q f B)
    (hi : LinearIndependent (scalars L) v) (hz : IsPrimitiveRoot ζ f) :
    LinearIndependent (field q) (lifted v f ζ) := by
  have hζ := generated_mem (h.roots ζ hz.pow_eq_one)
  have hh := linear_product h.field_le hi (phase_independent h.independent h.pos hz)
    (fun _ => pow_mem hζ _)
  exact hh.comp _ finProdFinEquiv.symm.injective

theorem phase_vector (v : Fin r → ℂ) (hf : 0<f) (hz : IsPrimitiveRoot ζ f)
    (i : Fin r) (ht : τ^f=1) :
    τ*v i∈Submodule.span ℚ (Set.range (lifted v f ζ)) := by
  have ht' := Shape.phase_span hf hz ((Shape.phase_iff hf).mpr ht)
  clear ht
  induction ht' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    apply Submodule.subset_span
    refine ⟨finProdFinEquiv (i,⟨n,mem_range.mp hn⟩),?_⟩
    simp [lifted]
  | zero => rw [zero_mul];exact zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul];exact add_mem ha hb
  | smul a _ _ ha =>
    rw [smul_mul_assoc]
    exact Submodule.smul_of_tower_mem _ a ha

theorem phase_span (v : Fin r → ℂ) (hf : 0<f) (hz : IsPrimitiveRoot ζ f)
    (ht : τ^f=1) (hx : x∈Submodule.span ℚ (Set.range (lifted v f ζ))) :
    τ*x∈Submodule.span ℚ (Set.range (lifted v f ζ)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    unfold lifted
    dsimp only
    rw [←mul_assoc]
    apply phase_vector v hf hz
    rw [mul_pow,ht,one_mul,←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  | zero => rw [mul_zero];exact zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add];exact add_mem ha hb
  | smul a _ _ ha => rw [mul_smul_comm];exact Submodule.smul_mem _ a ha

theorem stable (v : Fin r → ℂ) (hf : 0<f) (hz : IsPrimitiveRoot ζ f)
    (ht : τ^f=1) : Stable (lifted v f ζ) τ := by
  have hn := Shape.phase_ne hf ((Shape.phase_iff hf).mpr ht)
  refine ⟨hn,fun x => ⟨fun hx => ?_,phase_span v hf hz ht⟩⟩
  simpa only [inv_mul_cancel_left₀ hn] using phase_span v hf hz
    (show (τ⁻¹)^f=1 by rw [inv_pow,ht,inv_one]) hx


end Toric

end ComplexGap

end Directions.Critical
