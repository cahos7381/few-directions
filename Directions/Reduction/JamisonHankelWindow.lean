module

public import Directions.Reduction.FeketeRates

/-!
# Asymmetric lower and upper estimates for a Hankel determinant
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Fekete Frost MaxVol Plex Filter MeasureTheory Matrix
open scoped Classical Topology Matrix

variable {v x y z : ℂ} {w : ℂ → ℂ} {P A S : Finset ℂ} {l n : ℕ}
variable {ι : Type*} {L : Filter ι} {Q R I J : ι → Finset ℂ}
  {μ ν : Measure ℂ} {C α B : ℝ} {u : ι → ℂ} {a : ι → ℂ → ℂ}
  {f g : ι → ℂ → ℝ} {F G : ℂ → ℝ}



variable [L.NeBot] [IsFiniteMeasure μ] {b r : ι → ℕ} {d : ι → ℝ} {E M : ℝ}

/-- Any sublinear rank budget has the same upper exponent at bounded exponential scale. -/
theorem jamison_hankel_ceiling (h : Cloud L Q I μ C α B)
    (hr : ∀ᶠ i in L, R i⊆Q i)
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (hl : ∀ᶠ i in L, (I i).card=b i)
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F)
    (he : 0≤E) (ht : Thin L Q r) (hm : energy μ μ v + (∫ x, F x ∂μ) < M) :
    ∀ᶠ i in L, Ceiling (Q i).card (b i) (r i) E (u i) (a i) (R i) M := by
  refine moving_upper (d:=fun _ => E) h hr hu hv hs hl ha hf (Eventually.of_forall fun _ => he)
    ht ?_ hm
  unfold Thin at ht
  simpa using ht.mul_const E

/-- The upper exponent also accommodates slowly diverging perturbation scales. -/
theorem jamison_hankel_moving_ceiling (h : Cloud L Q I μ C α B)
    (hr : ∀ᶠ i in L, R i⊆Q i)
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (hl : ∀ᶠ i in L, (I i).card=b i)
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F)
    (hd : ∀ᶠ i in L, 0≤d i) (ht : Thin L Q r)
    (hc : Tendsto (fun i => (r i:ℝ)/((Q i).card:ℝ)*d i) L (𝓝 0))
    (hm : energy μ μ v + (∫ x, F x ∂μ) < M) :
    ∀ᶠ i in L, Ceiling (Q i).card (b i) (r i) (d i) (u i) (a i) (R i) M :=
  moving_upper h hr hu hv hs hl ha hf hd ht hc hm

/-- Saturation is only needed at the parameter chosen for the lower test. -/
theorem jamison_hankel_witness [IsFiniteMeasure ν] (h : Cloud L Q I μ C α B)
    (hr : ∀ᶠ i in L, R i⊆Q i)
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (hl : ∀ᶠ i in L, (I i).card=b i)
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F)
    (k : Cloud L Q (fun i => R i \ I i) ν C α B)
    {c : ℝ} (hx : ∀ x∈BandGap.live μ, barrier μ v F x≤c)
    (hy : ∀ᵐ y ∂ν, c<barrier μ v F y) :
    ∃ (r : ι → ℕ) (E : ℝ), Thin L Q r ∧ 0≤E ∧
      ∀ M : ℝ, M < energy μ μ v + (∫ x, F x ∂μ) →
        ∀ᶠ i in L, Reaches (Q i).card (b i) (r i) E (u i) (a i) (R i) M := by
  have ht : Thin L Q (fun i => cost (Q i).card (u i) (a i) (R i) (I i)) :=
    cost_limit h (fun _ he => screening h k hr hu hv hs ha hf hx hy he)
  obtain ⟨E,hE,hh⟩ := moving_lower h hr hu hv hs hl ha hf (Eventually.of_forall fun _ => le_rfl)
  exact ⟨_,E,ht.twice,hE,hh⟩

end Directions
