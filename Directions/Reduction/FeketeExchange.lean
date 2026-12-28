module

public import Directions.Reduction.FeketeMotion

/-!
# Uniform exponential comparison of every one-point exchange
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Fekete

open scoped Classical Topology Matrix
open Frost MaxVol Plex Filter MeasureTheory
variable {v x y z : ℂ} {w : ℂ → ℂ} {P A S : Finset ℂ} {l n : ℕ}

variable {ι : Type*} {L : Filter ι} {Q R I J : ι → Finset ℂ}
  {μ ν : Measure ℂ} {C α B : ℝ} {u : ι → ℂ} {a : ι → ℂ → ℂ}
  {f g : ι → ℂ → ℝ} {F G : ℂ → ℝ}

variable [L.NeBot] [IsFiniteMeasure μ]

def barrier (μ : Measure ℂ) (v : ℂ) (F : ℂ → ℝ) (x : ℂ) := -(F x + 2*U μ v x)

theorem barrier_continuous (h : Cloud L Q I μ C α B) (hv : v.im≠0) (hf : Continuous F) :
    Continuous (barrier μ v F) :=
  (hf.add (continuous_const.mul (h.continuous_at_view hv))).neg

theorem exchange_limit (h : Cloud L Q I μ C α B) (hr : ∀ᶠ i in L, R i⊆Q i)
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in L, ∀ x∈I i, ∀ y∈R i \ I i,
      |Real.log (ratio (u i) (a i) (I i) x y) / ((Q i).card:ℝ) -
       (barrier μ v F x - barrier μ v F y)| < ε := by
  have ht := jac_tracks h hu hv
  have hp : 0<ε/10 := by positivity
  filter_upwards [hr,hs,ha _ hp,ht _ hp,gap_tracks h hu hv hp] with i hi hc hw hj hg
  intro x hx y hy
  have hx' := hc.sub hx
  have hy' := (mem_sdiff.mp hy).1
  have h₁ := hw x hx'
  have h₂ := hw y hy'
  have h₃ := hj x (hi hx')
  have h₄ := hj y (hi hy')
  have h₅ := hg _ (hi hx') _ (hi hy')
  unfold logWeight at h₁ h₂ h₃ h₄
  rw [hc.log_ratio hx hy]
  unfold barrier
  rw [abs_lt] at h₁ h₂ h₃ h₄ h₅ ⊢
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ h₅ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,he]

theorem exchange_order (h : Cloud L Q I μ C α B) (hr : ∀ᶠ i in L, R i⊆Q i)
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in L, ∀ x∈I i, ∀ y∈R i \ I i,
      barrier μ v F x < barrier μ v F y + ε := by
  filter_upwards [hs,exchange_limit h hr hu hv hs ha he] with i hc hh
  intro x hx y hy
  have hk := Real.log_nonpos (hc.ratio_pos hx hy).le (hc.exchange hx hy)
  have hn := div_nonpos_of_nonpos_of_nonneg hk (Nat.cast_nonneg (α:=ℝ) (Q i).card)
  linarith only [hn,(abs_lt.mp (hh x hx y hy)).1]

end Fekete

end Directions
