module

public import Directions.Reduction.FeketeExchange

/-!
# Threshold separation directly from the exchange inequality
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

open BandGap

theorem live_subset {f : ℂ → ℝ} (hf : Continuous f) {b : ℝ}
    (hb : ∀ᵐ z ∂μ, f z≤b) (hx : x∈live μ) : f x ≤ b := by
  by_contra! h
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.eventually (lt_mem_nhds h))
  rw [ae_iff] at hb
  exact (hx r hr).ne' (measure_mono_null (fun _ hz => not_le.mpr (hs hz)) hb)

theorem live_disk (h : Cloud L Q I μ C α B) : IsCompact (live μ) := by
  refine (isCompact_closedBall (0:ℂ) B).of_isClosed_subset (live_closed μ) ?_
  intro x hx
  simpa using live_subset continuous_norm h.compact hx

theorem live_nonempty (hp : μ≠0) : (live μ).Nonempty := by
  have : NeZero μ := ⟨hp⟩
  exact (live_ae μ).exists

variable [IsFiniteMeasure μ]

theorem positive_test (h : Cloud L Q I μ C α B) (hf : Continuous F)
    (hn : ∀ x, 0≤F x) (hp : x∈live μ) (hx : 0<F x) :
    ∀ᶠ i in L, ∃ z∈I i, 0<F z := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.eventually (lt_mem_nhds hx))
  have hu : 0<∫ z, F z ∂μ := by
    apply (integral_pos_iff_support_of_nonneg hn (continuous_integrable h.compact hf)).mpr
    exact (hp r hr).trans_le (measure_mono fun _ hz => (show (0:ℝ)<_ from hs hz).ne')
  filter_upwards [(h.weak _ hf).eventually (lt_mem_nhds hu)] with i hi
  by_contra! he
  exact hi.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sum_nonpos he) (Nat.cast_nonneg _))

theorem around_test (h : Cloud L Q I μ C α B) (hf : Continuous F)
    (hp : x∈live μ) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ i in L, ∃ z∈I i, |F z-F x|<δ := by
  let g := fun z => max 0 (δ-|F z-F x|)
  have hg : Continuous g := by unfold g;fun_prop
  have ht := positive_test h hg (fun _ => le_max_left ..) hp (by simp [g,hd])
  filter_upwards [ht] with i hi
  obtain ⟨z,hz,hz'⟩ := hi
  exact ⟨z,hz,sub_pos.mp ((lt_max_iff.mp hz').resolve_left (lt_irrefl _))⟩

variable [L.NeBot] [IsFiniteMeasure ν]

theorem support_order (h : Cloud L Q I μ C α B)
    (k : Cloud L Q (fun i => R i \ I i) ν C α B) (hr : ∀ᶠ i in L, R i⊆Q i)
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F)
    (hx : x∈live μ) (hy : y∈live ν) : barrier μ v F x ≤ barrier μ v F y := by
  by_contra! hh
  have hp : 0<(barrier μ v F x-barrier μ v F y)/4 := by linarith
  have hb := barrier_continuous h hv hf
  obtain ⟨i,⟨x',hx',h₁⟩,⟨y',hy',h₂⟩,h₃⟩ := ((around_test h hb hx hp).and
    ((around_test k hb hy hp).and (exchange_order h hr hu hv hs ha hp))).exists
  linarith only [abs_lt.mp h₁,abs_lt.mp h₂,h₃ x' hx' y' hy',hh]

theorem threshold (h : Cloud L Q I μ C α B)
    (k : Cloud L Q (fun i => R i \ I i) ν C α B) (hr : ∀ᶠ i in L, R i⊆Q i)
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F)
    (hp : μ≠0) : ∃ c : ℝ, (∀ x∈live μ, barrier μ v F x ≤ c) ∧
      (∀ y∈live ν, c ≤ barrier μ v F y) := by
  obtain ⟨x,hx,hm⟩ := (live_disk h).exists_isMaxOn (live_nonempty hp)
    (barrier_continuous h hv hf).continuousOn
  exact ⟨_,fun _ hz => hm hz,fun _ hy => support_order h k hr hu hv hs ha hf hx hy⟩

end Fekete

end Directions
