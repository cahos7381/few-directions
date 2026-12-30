module

public import Lift30.Ranks.ScoreVisit

/-! # Passing the transported height and exchange equations to the square limit -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths
namespace Lift30.Second

variable {K : Type*} [TopologicalSpace K] {R : Readout K} {w : World K}
  {N : ℕ → ℕ} {τ : ℤ → ℝ} {C : ℝ} {P : Packet R w N τ C}
  {x : Layer K (8*C)}

namespace Visit
variable (V : Visit P x)

theorem read_r (m : ℕ) (j i : ℤ) :
    r (V.y m) j i = R.activity w (V.t m+j) * weight (P.c (V.φ m) (V.t m+j)) := by
  rw [y,r_shift,P.state_r]

theorem read_s (m : ℕ) (j i : ℤ) :
    s (V.y m) j i = R.activity w (V.t m+j) *
      (weight (P.c (V.φ m) (V.t m+j))*P.c (V.φ m) (V.t m+j)) := by
  rw [y,s_shift,P.state_s]

theorem r_limit (j i : ℤ) : Tendsto (fun m => r (V.y m) j i) atTop (𝓝 (r x j i)) :=
  ((continuous_r j i).tendsto x).comp V.limit

theorem s_limit (j i : ℤ) : Tendsto (fun m => s (V.y m) j i) atTop (𝓝 (s x j i)) :=
  ((continuous_s j i).tendsto x).comp V.limit

theorem velocity_limit (i : ℤ) :
    Tendsto (fun m => R.velocity w (V.index m i)) atTop (𝓝 (R.vel x i)) :=
  (((R.continuous_vel i).tendsto x).comp V.limit).congr'
    (Eventually.of_forall (fun _ => V.read_vel _ _))

include V

theorem edge {j i l : ℤ} (h : swap x j i l) :
    r x j 0*(lifted x i-lifted x l) = s x j 0*(R.vel x i-R.vel x l) := by
  have ht := (V.r_limit j 0).mul ((V.height_limit j i).sub (V.height_limit j l))
  rw [V.transport j i,V.transport j l] at ht
  have hu := (V.s_limit j 0).mul ((V.velocity_limit i).sub (V.velocity_limit l))
  refine tendsto_nhds_unique_of_eventuallyEq ht hu ?_
  filter_upwards [V.swap_stable h] with m hm
  rw [V.read_r,V.read_s,P.height_edge _ ((V.read_swap m j i l).mp hm)]
  ring

theorem equations : Equations R x := by
  refine ⟨V.transport,?_,?_,?_,?_,fun _ _ _ h => V.edge h⟩
  · intro j i
    refine tendsto_nhds_unique_of_eventuallyEq (V.r_limit j i) (V.r_limit j 0)
      (Eventually.of_forall ?_)
    intro m
    exact (V.read_r m j i).trans (V.read_r m j 0).symm
  · intro j i
    refine tendsto_nhds_unique_of_eventuallyEq (V.s_limit j i) (V.s_limit j 0)
      (Eventually.of_forall ?_)
    intro m
    exact (V.read_s m j i).trans (V.read_s m j 0).symm
  · intro j
    apply ge_of_tendsto (V.r_limit j 0)
    refine Eventually.of_forall ?_
    intro m
    rw [y,r_shift]
    exact P.state_nonneg _ _ _
  · intro j
    have ht := (V.r_limit j 0).add (V.s_limit j 0).abs
    have hu := ((R.continuous_act j).tendsto x).comp V.limit
    refine tendsto_nhds_unique_of_eventuallyEq ht hu (Eventually.of_forall ?_)
    intro m
    dsimp only [Function.comp_apply]
    rw [y,r_shift,s_shift,P.state_norm,P.state_activity]

end Visit

end Lift30.Second

namespace Lift30.Second

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Readout K} {w : World K} {N : ℕ → ℕ} {τ : ℤ → ℝ} {C : ℝ}

theorem Packet.ae_equations (P : Packet R w N τ C) {φ : ℕ → ℕ} {π : ProbabilityMeasure (Layer K (8*C))}
    (hφ : Tendsto φ atTop atTop) (h : Square.PathLimit (N ∘ φ) (P.state ∘ φ) π) :
    ∀ᵐ x ∂(π : Measure (Layer K (8*C))), Equations R x := by
  filter_upwards [h.visits] with x hx
  obtain ⟨ψ,t,a,hψ,ht,ha,hr⟩ := hx
  exact Visit.equations (P:=P) (x:=x) ⟨φ ∘ ψ,t,a,hφ.comp hψ,ht,ha,hr⟩

end Lift30.Second
