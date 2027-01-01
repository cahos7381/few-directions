/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Coordinates.MixedSaturation

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Exact comparison between geometric and multiplier growth. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

open Shape

theorem Coordinates.sandwich (h : Coordinates L u q f B) :
    ∃ m : ℕ, ∀ n : ℕ, ((insert 1 L)^n).card≤f*(n • B).card ∧
      f*(n • B).card≤((insert 1 L)^(n+m)).card := by
  obtain ⟨m,a,_,ha,hm⟩ := uniform_denominator h.nonzero (E:=phases f)
    (fun z hz => h.roots z ((phase_iff h.pos).mp hz))
  refine ⟨m,fun n => ?_⟩
  rw [←h.saturation_card]
  constructor
  · apply card_le_card
    exact fun z hz => Finset.mem_mul.mpr ⟨1,one_phase h.pos,z,hz,one_mul _⟩
  rw [←card_image_of_injective _ (mul_right_injective₀ ha)]
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,z,hz,rfl⟩ := Finset.mem_mul.mp hy
  rw [←mul_assoc,add_comm,pow_add]
  exact mul_mem_mul (hm t ht) hz

theorem Coordinates.growth (h : Coordinates L u q f B) :
    ∃ κ : ℝ, 0<κ ∧ Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1)) atTop (𝓝 κ) ∧
      Shape.Asymptotic L (d+1) ((f:ℝ)*κ) := by
  obtain ⟨κ,hκ,ht⟩ := Lattice.growth (Nat.succ_pos d) h.origin h.generate
  obtain ⟨m,hm⟩ := h.sandwich
  exact ⟨κ,hκ,ht,Toric.transfer (u:=fun n => (n • B).card) (v:=fun n => ((insert 1 L)^n).card) ht hm⟩

end Mixed

end ComplexGap

end Directions.Critical
