/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricCartesian

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace RealModel

namespace Cartesian

open Real Levels
open scoped Topology
variable {V : Finset (ℝ × ℝ)} {d n D : ℕ}

/-- For every fixed external template and every positive integer d, the
normalized excess tends either to a nonnegative integer or to infinity. -/
theorem quantized (he : ∀ z∈V,z.2≠0) (hd : 1≤d) :
    (∃! D : ℕ, ∀ mark, Tendsto (scaleExcess V d mark) atTop (𝓝 (D:ℝ))) ∨
      ∀ mark, Tendsto (scaleExcess V d mark) atTop atTop := by
  have he' : ∀ z∈liftTemplate V,z.2≠0 := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact Complex.ofReal_ne_zero.mpr (he p hp)
  rw [normalized_divergence hd]
  simp_rw [normalized_limit hd]
  exact Toric.all_limits he' hd

/-- The sharp finite spectrum with the number of exceptional points fixed. -/
theorem quantized_spectrum (hd : 1≤d) (n D : ℕ) :
    (∃ V : Finset (ℝ × ℝ), V.card=n ∧ Raised V ∧
      ∀ mark, Tendsto (scaleExcess V d mark) atTop (𝓝 (D:ℝ))) ↔
    3≤n ∧ (D=0 ∨ (n=d+1 ∧ D<d) ∨ d+2≤n) := by
  simp_rw [normalized_limit hd]
  change _ ↔ Toric.Allowed d n D
  rw [←Toric.spectrum hd]
  constructor
  · rintro ⟨V,hc,hv,hl⟩
    obtain ⟨hp,ha⟩ := raised_iff.mp hv
    exact ⟨_,(lift_card _).trans hc,real_lift _,hp,ha,hl⟩
  rintro ⟨T,hc,hr,hp,ha,hl⟩
  obtain ⟨V,rfl⟩ := Free.cartesian_lift hr
  exact ⟨V,(lift_card _).symm.trans hc,raised_iff.mpr ⟨hp,ha⟩,hl⟩

theorem quantized_infinity (hd : 1≤d) (n : ℕ) :
    (∃ V : Finset (ℝ × ℝ), V.card=n ∧ Raised V ∧
      ∀ mark, Tendsto (scaleExcess V d mark) atTop atTop) ↔ d+2≤n := by
  simp_rw [normalized_divergence hd]
  rw [←Toric.infinity_iff hd]
  constructor
  · rintro ⟨V,hc,hv,hl⟩
    obtain ⟨hp,ha⟩ := raised_iff.mp hv
    exact ⟨_,(lift_card _).trans hc,real_lift _,hp,ha,hl⟩
  rintro ⟨T,hc,hr,hp,ha,hl⟩
  obtain ⟨V,rfl⟩ := Free.cartesian_lift hr
  exact ⟨V,(lift_card _).symm.trans hc,raised_iff.mpr ⟨hp,ha⟩,hl⟩


end Cartesian

end RealModel

end ComplexGap

end Directions.Critical
