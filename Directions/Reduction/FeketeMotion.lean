module

public import Directions.Reduction.FeketeFields

/-!
# A convergent nonreal parameter and uniform convergence on moving rows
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

def logWeight (Q : Finset ℂ) (w : ℂ → ℂ) (z : ℂ) :=
  Real.log ‖w z‖ / (Q.card:ℝ)

theorem jac_tracks (h : Cloud L Q I μ C α B) (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0) :
    Tracks L Q (fun i => logWeight (Q i) (jac (I i) (u i))) (U μ v) := by
  obtain ⟨T,ht,hv',hn,hu'⟩ := local_parameter hu hv
  have hh := ht.prod (isCompact_closedBall (0:ℂ) B)
  have hs : T ×ˢ Metric.closedBall (0:ℂ) B ⊆ T ×ˢ (Set.univ : Set ℂ) :=
    Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _)
  have hc := hh.uniformContinuousOn_of_continuous ((h.continuous_potential ht hn).mono hs)
  intro ε he
  have hp : 0<ε/2 := by positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc _ hp
  filter_upwards [hu',h.bound,h.uniform_jac ht hn hp,Metric.tendsto_nhds.mp hu δ hδ]
    with i hui hb hj hi
  intro x hx
  have hz : x ∈ Metric.closedBall (0:ℂ) B := by simpa using hb x hx
  have ha : dist (U μ (u i) x) (U μ v x) < ε/2 :=
    hd (u i,x) ⟨hui,hz⟩ (v,x) ⟨hv',hz⟩
      (by rw [Prod.dist_eq]; exact max_lt hi (by simpa using hδ))
  have hk := hj _ hui _ hx
  rw [Real.dist_eq,abs_lt] at ha
  unfold logWeight
  rw [abs_lt] at hk ⊢
  constructor <;> linarith

omit [L.NeBot] [IsFiniteMeasure μ] in
theorem gap_tracks (h : Cloud L Q I μ C α B) (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in L, ∀ x∈Q i, ∀ y∈Q i, |Real.log (gap (u i) y x) / ((Q i).card:ℝ)| < ε := by
  obtain ⟨T,ht,-,hn,hu'⟩ := local_parameter hu hv
  filter_upwards [hu',h.single_gap ht hn he] with i hui hi
  exact fun x hx y hy => hi _ hui y hy x hx

theorem score_limit (h : Cloud L Q I μ C α B) (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F) :
    Tendsto (fun i => Real.log (score (u i) (a i) (I i)) / ((Q i).card:ℝ)^2) L
      (𝓝 (energy μ μ v + ∫ x, F x ∂μ)) := by
  have hi := jac_tracks h hu hv
  have hj := (ha.restrict (hs.mono fun _ he => he.sub)).integral h hf
  have ht := hi.restrict h.sub
  have he := (ht.integral h (h.continuous_at_view hv)).add hj
  apply he.congr'
  filter_upwards [hs] with i hh
  exact (hh.log_score _).symm

end Fekete

end Directions
