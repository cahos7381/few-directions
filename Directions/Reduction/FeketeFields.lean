module

public import Directions.Reduction.FeketeRatio

/-!
# Fields on moving finite supports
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

/-- Uniform convergence of array values on the points at which they are used. -/
def Tracks (L : Filter ι) (R : ι → Finset ℂ) (f : ι → ℂ → ℝ) (F : ℂ → ℝ) :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ i in L, ∀ x∈R i, |f i x - F x| < ε

theorem Tracks.restrict (h : Tracks L Q f F) (hr : ∀ᶠ i in L, R i⊆Q i) :
    Tracks L R f F := by
  intro ε he
  filter_upwards [h ε he,hr] with i hi hs
  exact fun _ hx => hi _ (hs hx)

theorem Tracks.add (h : Tracks L Q f F) (k : Tracks L Q g G) :
    Tracks L Q (fun i x => f i x + g i x) (fun x => F x + G x) := by
  intro ε he
  have hp : 0<ε/2 := by positivity
  filter_upwards [h _ hp,k _ hp] with i hf hg
  intro x hx
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp (hf x hx),abs_lt.mp (hg x hx)]

theorem Tracks.sub (h : Tracks L Q f F) (k : Tracks L Q g G) :
    Tracks L Q (fun i x => f i x - g i x) (fun x => F x - G x) := by
  intro ε he
  have hp : 0<ε/2 := by positivity
  filter_upwards [h _ hp,k _ hp] with i hf hg
  intro x hx
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp (hf x hx),abs_lt.mp (hg x hx)]

theorem Tracks.congr (h : Tracks L R f F) (hg : ∀ᶠ i in L, ∀ x∈R i, g i x=f i x) :
    Tracks L R g F := by
  intro ε he
  filter_upwards [h ε he,hg] with i hi hs
  intro x hx
  rw [hs x hx]
  exact hi x hx

theorem tracks_constant {b : ι → ℝ} {c : ℝ} (h : Tendsto b L (𝓝 c)) (Q : ι → Finset ℂ) :
    Tracks L Q (fun i _ => b i) (fun _ => c) := by
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp h ε he] with i hi
  exact fun _ _ => by simpa only [Real.dist_eq] using hi

theorem Tracks.integral (h : Tracks L I f F) (hc : Cloud L Q I μ C α B) (hf : Continuous F) :
    Tendsto (fun i => Frost.average (Q i).card (I i) (f i)) L (𝓝 (∫ x, F x ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0<ε/2 := by positivity
  filter_upwards [h _ hp,hc.card_pos,hc.sub,Metric.tendsto_nhds.mp (hc.weak _ hf) _ hp]
    with i hi hn hs hw
  rw [Real.dist_eq] at hw ⊢
  have hw' := average_error hn (card_le_card hs) hp.le (fun x hx => (hi x hx).le)
  rw [abs_lt] at hw ⊢
  rw [abs_le] at hw'
  constructor <;> linarith

theorem local_parameter (hu : Tendsto u L (𝓝 v)) (hv : v.im ≠ 0) :
    ∃ T : Set ℂ, IsCompact T ∧ v∈T ∧ (∀ t∈T, t.im≠0) ∧ ∀ᶠ i in L, u i∈T := by
  have hp : 0 < |v.im| / 2 := by positivity
  refine ⟨Metric.closedBall v (|v.im| / 2),isCompact_closedBall ..,
    Metric.mem_closedBall_self hp.le,?_,hu.eventually (Metric.closedBall_mem_nhds _ hp)⟩
  intro t ht he
  rw [Metric.mem_closedBall,dist_eq_norm] at ht
  have hk := (abs_im_le_norm (t-v)).trans ht
  rw [sub_im,he,zero_sub,abs_neg] at hk
  linarith

end Fekete

end Directions
