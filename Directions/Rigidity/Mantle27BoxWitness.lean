module

public import Directions.Rigidity.Mantle27BoxEntropy

/-!
# The uniform entropy estimate rules out small-gradient witnesses
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Wolff


open Complex Metric
variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h δ r t R M C x y : ℝ}

theorem WeakBoxMass.excludes (h : WeakBoxMass R M) (hδ : 0 < δ)
    (hw : ∀ t : ℝ, 0 < t → ∃ u : ℂ → ℝ, ContDiff ℝ 2 u ∧
      (∀ z : ℂ, 0 ≤ lap u z) ∧
      (∀ z : ℂ, |dx u z| ≤ M) ∧ (∀ z : ℂ, |dy u z| ≤ M) ∧
      δ ≤ ∫ z in Q R ∩ {z | |dx u z| < t ∧ |dy u z| < t}, lap u z) : False := by
  obtain ⟨t,ht,hsmall⟩ := h δ hδ
  obtain ⟨u,hu,hl,hx,hy,hm⟩ := hw t ht
  exact hm.not_gt (hsmall u hu (fun z _ => hl z) (fun z _ => hx z) (fun z _ => hy z))

theorem WeakBoxMass.excludes_total (h : WeakBoxMass R M) (hδ : 0 < δ)
    (hw : ∀ t : ℝ, 0 < t → ∃ u : ℂ → ℝ, ContDiff ℝ 2 u ∧
      (∀ z : ℂ, 0 ≤ lap u z) ∧
      (∀ z : ℂ, |dx u z| ≤ M) ∧ (∀ z : ℂ, |dy u z| ≤ M) ∧
      Integrable (lap u) ∧ (∫ z, lap u z) = C ∧
      δ ≤ ∫ z in Q R ∩ {z | |dx u z| < t ∧ |dy u z| < t}, lap u z) : False := by
  apply h.excludes hδ
  intro t ht
  obtain ⟨u,hu,hl,hx,hy,_,_,hm⟩ := hw t ht
  exact ⟨u,hu,hl,hx,hy,hm⟩

end Directions.Wolff
