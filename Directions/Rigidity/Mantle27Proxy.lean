module

public import Directions.Rigidity.Mantle27TraceMove

/-!
# Integration of the upper bound for a symmetric mean
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
  {u v : Ω → ℝ} {F φ : ℝ → ℝ} {K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

variable {E : Set ℝ} {t q ε : ℝ}

def proxy (u v : Ω → ℝ) (μ : Measure ℝ) (F φ : ℝ → ℝ) (E : Set ℝ)
    (q t ε : ℝ) (p : Ω × ℝ) :=
  movedMean u v μ φ t p + movedMean (fun w => -u w) v μ φ t p +
    movedTrace u F φ t p + (2*ε)*φ p.2 -
    q * (movedMass u v E φ t p + movedMass (fun w => -u w) v E φ t p)

theorem Sweep.proxy_int (hs : Sweep ρ u v) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (he : MeasurableSet E) (hb : volume E ≠ ⊤) (hf : FlatTest φ K)
    (hj : Integrable φ) (hm : Measurable F) (hi : Integrable F) (q ε : ℝ) (ht : 0 < t) :
    Integrable (proxy u v μ F φ E q t ε) (ρ.prod volume) :=
  ((((hs.mean_int μ hf ht).fun_add (hs.flip.mean_int μ hf ht)).fun_add
    (hs.trace_int hf hm hi t)).fun_add ((hj.comp_snd ρ).const_mul (2*ε))).sub'
    (((hs.mass_int he hb hf t).fun_add (hs.flip.mass_int he hb hf t)).const_mul q)

theorem Sweep.proxy_eval (hs : Sweep ρ u v)
    (he : MeasurableSet E) (hb : volume E ≠ ⊤) (hf : FlatTest φ K)
    (hj : Integrable φ) (hm : Measurable F) (hi : Integrable F) (ht : 0 < t)
    (h : 0 ≤ ∫ p, proxy u v μ F φ E q t ε p ∂ρ.prod volume) :
    q * ((∫ w, v w * massPush (volume.restrict E) φ t (u w) ∂ρ) +
         (∫ w, v w * massPush (volume.restrict E) φ t (-u w) ∂ρ)) ≤
    (∫ w, v w * kernelPush μ φ t (u w) (v w) ∂ρ) +
    (∫ w, v w * kernelPush μ φ t (-u w) (v w) ∂ρ) +
    (∫ w, Mantle.horizontal F φ t (u w) ∂ρ) + (2*ε)*(∫ p : Ω × ℝ, φ p.2 ∂ρ.prod volume) := by
  have h₁ := hs.mean_int μ hf ht
  have h₂ := hs.flip.mean_int μ hf ht
  have h₃ := hs.trace_int hf hm hi t
  have h₄ := (hj.comp_snd ρ).const_mul (2*ε)
  have h₅ := hs.mass_int he hb hf t
  have h₆ := hs.flip.mass_int he hb hf t
  unfold proxy at h
  rw [integral_sub (((h₁.fun_add h₂).fun_add h₃).fun_add h₄)
      ((h₅.fun_add h₆).const_mul q),
    integral_add ((h₁.fun_add h₂).fun_add h₃) h₄,
    integral_add (h₁.fun_add h₂) h₃,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,integral_add h₅ h₆,
    hs.mean_eval μ hf ht,hs.flip.mean_eval μ hf ht,hs.trace_eval hf hm hi t,
    hs.mass_eval he hb hf t,hs.flip.mass_eval he hb hf t] at h
  exact sub_nonneg.mp h

theorem Sweep.proxy_estimate (hs : Sweep ρ u v)
    (he : MeasurableSet E) (hb : volume E ≠ ⊤) (hf : FlatTest φ K)
    (hj : Integrable φ) (hm : Measurable F) (hi : Integrable F)
    {e : ℝ → ℝ} (he₀ : Tendsto e (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ ∫ p, proxy u v μ F φ E q t (e t) p ∂ρ.prod volume) :
    SweepEstimate ρ u v μ F φ E q := by
  refine ⟨fun t => (2*e t)*(∫ p : Ω × ℝ, φ p.2 ∂ρ.prod volume),?_,?_⟩
  · simpa using (he₀.const_mul 2).mul_const (∫ p : Ω × ℝ, φ p.2 ∂ρ.prod volume)
  filter_upwards [self_mem_nhdsWithin,h] with t ht hh
  exact hs.proxy_eval he hb hf hj hm hi ht hh

end Directions.Mantle
