/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripSpectrum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace RealModel

namespace Cartesian

/-! Purely real statements for directions determined by a long line and
a fixed set of exceptional points. -/

open Real Levels.Strip
variable {V : Finset (ℝ × ℝ)} {a : ℝ} {r : ℕ}

def scaledExcess (V : Finset (ℝ × ℝ)) (mark : ℕ → Bool) (k : ℕ) : ℝ :=
  (leastExcess V k (mark k):ℝ)*log k/((k:ℝ)*log (log k))

theorem scaled_eq (V : Finset (ℝ × ℝ)) (mark : ℕ → Bool) :
    scaledExcess V mark = normalized (liftTemplate V) mark := by
  funext k
  rw [scaledExcess,normalized,least_eq]

theorem complete_limits (he : ∀ z∈V,z.2≠0) :
    (∃! D : ℕ, ∀ mark, Tendsto (scaledExcess V mark) atTop (nhds (D:ℝ))) ∨
    ∀ mark, Tendsto (scaledExcess V mark) atTop atTop := by
  have he' : ∀ z∈liftTemplate V,z.2≠0 := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact Complex.ofReal_ne_zero.mpr (he p hp)
  simp_rw [scaled_eq]
  exact limits he'

theorem realizes (r D : ℕ) :
    (∃ V : Finset (ℝ × ℝ), V.card=r ∧ Raised V ∧
      ∀ mark, Tendsto (scaledExcess V mark) atTop (nhds (D:ℝ))) ↔ 3≤r := by
  rw [←finite_spectrum r D]
  constructor
  · rintro ⟨V,hc,hv,hs⟩
    obtain ⟨hp,ha⟩ := raised_iff.mp hv
    simp_rw [scaled_eq] at hs
    exact ⟨_,(lift_card _).trans hc,real_lift _,hp,ha,hs⟩
  rintro ⟨T,hc,hr,hp,ha,hl⟩
  refine ⟨T.image (fun p => (p.1.re,p.2.re)),?_,raised_iff.mpr ?_,?_⟩
  · exact ((lift_card _).symm.trans (congrArg Finset.card (lift_re hr))).trans hc
  · rw [lift_re hr]; exact ⟨hp,ha⟩
  simp_rw [scaled_eq,lift_re hr]
  exact hl

theorem realizes_infinity (r : ℕ) :
    (∃ V : Finset (ℝ × ℝ), V.card=r ∧ Raised V ∧
      ∀ mark, Tendsto (scaledExcess V mark) atTop atTop) ↔ 3≤r := by
  rw [←unbounded_spectrum r]
  constructor
  · rintro ⟨V,hc,hv,hs⟩
    obtain ⟨hp,ha⟩ := raised_iff.mp hv
    simp_rw [scaled_eq] at hs
    exact ⟨_,(lift_card _).trans hc,real_lift _,hp,ha,hs⟩
  rintro ⟨T,hc,hr,hp,ha,hl⟩
  refine ⟨T.image (fun p => (p.1.re,p.2.re)),?_,raised_iff.mpr ?_,?_⟩
  · exact ((lift_card _).symm.trans (congrArg Finset.card (lift_re hr))).trans hc
  · rw [lift_re hr]; exact ⟨hp,ha⟩
  simp_rw [scaled_eq,lift_re hr]
  exact hl


end Cartesian

end RealModel

end ComplexGap

end Directions.Critical
