module

public import Directions.Rigidity.Mantle27Strict

/-!
# Attainment and uniqueness of projected optimizers
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {u : X → ℂ} {d : X → ℝ}
variable {f g A D w : X → ℝ} {K : X → X → ℝ} {S : Set ℂ} {b : ℝ}

def bestValue (μ : Measure X) (K : X → X → ℝ) (A D w : X → ℝ) (b : ℝ) :=
  sSup (heightAt μ K A D w '' {f | Capped μ A b f})

theorem Surface.values_compact [IsSeparable μ] (h : Surface μ K A D w) (b : ℝ) :
    IsCompact (heightAt μ K A D w '' {f | Capped μ A b f}) := by
  apply IsSeqCompact.isCompact
  intro a ha
  choose z hz he using ha
  obtain ⟨k,f,hk,hf,hw⟩ := Capped.weak_compact h.active hz
  refine ⟨_,⟨f,hf,rfl⟩,k,hk,?_⟩
  exact (h.continuous hw (fun n => (hz (k n)).fraction.box) hf.fraction.box).congr
    (fun n => he (k n))

theorem Surface.best_le [IsSeparable μ] (h : Surface μ K A D w)
    (hf : Capped μ A b f) : heightAt μ K A D w f ≤ bestValue μ K A D w b :=
  le_csSup (h.values_compact b).bddAbove (mem_image_of_mem _ hf)

theorem Surface.attains [IsSeparable μ] (h : Surface μ K A D w)
    (hb : ∃ f, Capped μ A b f) :
    ∃ f, Capped μ A b f ∧ heightAt μ K A D w f = bestValue μ K A D w b :=
  (h.values_compact b).sSup_mem ((show {f | Capped μ A b f}.Nonempty from hb).image _)

theorem gauge_of_compact (hu : Measurable u) (hs : IsCompact S) (hb : ∀ᵐ x ∂μ, u x ∈ S) :
    Integrable (sphereGauge u) μ :=
  compact_test_integrable hu hs hb
    ⟨fun y => Real.log (1+‖y‖^2),by fun_prop (disch := intros; positivity)⟩

/-- Equality of maximizers is measured after projection, including when
the projection is not injective. -/
theorem Surface.unique_image (h : Surface μ (logDistance u) A D w)
    (hu : Measurable u) (hs : IsCompact S) (hb : ∀ᵐ x ∂μ, u x ∈ S)
    (hn : ∀ᵐ p ∂μ.prod μ, u p.1 ≠ u p.2)
    (hf : Capped μ A b f) (hg : Capped μ A b g)
    (hm : ∀ z, Capped μ A b z → heightAt μ (logDistance u) A D w z ≤ heightAt μ (logDistance u) A D w f)
    (he : heightAt μ (logDistance u) A D w f ≤ heightAt μ (logDistance u) A D w g) :
    (partMeasure μ f).map u = (partMeasure μ g).map u := by
  have hd := hf.fraction.diff hg.fraction
  have h₀ : (∫ x, g x-f x ∂μ) = 0 := by
    rw [integral_sub hg.fraction.integrable hf.fraction.integrable,hg.mass,hf.mass,sub_self]
  have hi := gauge_of_compact hu hs hb
  have heq : interact μ (logDistance u) (fun x => g x-f x) (fun x => g x-f x) = 0 := by
    apply le_antisymm (logDistance_negative hu hn hi h.kernel _ hd h₀)
    have hl := h.expand hf.fraction hg.fraction 1
    rw [show (fun x => f x+1*(g x-f x)) = g by ext; ring] at hl
    linarith only [he,hl,h.optimal_tangent hf hg hm]
  exact (logDistance_gramZero hu hn hi h.kernel hd h₀ heq).projected
    hf.fraction hg.fraction hu hs hb

theorem Surface.unique [IsSeparable μ] (h : Surface μ (logDistance u) A D w)
    (hu : MeasurableEmbedding u) (hs : IsCompact S) (hb : ∀ᵐ x ∂μ, u x ∈ S)
    (hn : ∀ᵐ p ∂μ.prod μ, u p.1 ≠ u p.2)
    (hf : Capped μ A b f) (hg : Capped μ A b g)
    (hf' : heightAt μ (logDistance u) A D w f = bestValue μ (logDistance u) A D w b)
    (hg' : heightAt μ (logDistance u) A D w g = bestValue μ (logDistance u) A D w b) :
    f =ᵐ[μ] g :=
  hf.fraction.part_injective hg.fraction (hu.map_injective
    (h.unique_image hu.measurable hs hb hn hf hg
      (fun _ hz => (h.best_le hz).trans_eq hf'.symm) (hf'.trans hg'.symm).le))

end Directions.Mantle
