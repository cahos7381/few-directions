module

public import Directions.Reduction.FeketeBlocks

/-!
# Uniform exponential bounds along moving maximal subsets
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


theorem Tracks.bounded (ht : Tracks L I f F) (h : Cloud L Q I μ C α B) (hf : Continuous F) :
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ i in L, ∀ x∈I i, |f i x| ≤ D := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) B).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨1+|K|,by positivity,?_⟩
  filter_upwards [h.bound,h.sub,ht 1 zero_lt_one] with i hb hs hi
  intro x hx
  have hl := hK x (by simpa using hb _ (hs hx))
  rw [Real.norm_eq_abs] at hl
  rw [abs_le] at hl ⊢
  constructor <;> linarith only [hl,le_abs_self K,abs_lt.mp (hi x hx)]

theorem exp_pair {r D M : ℝ} (hr : 0<r) (hn : (0:ℝ)<n) (hm : |Real.log r/(n:ℝ)| ≤ M)
    (hd : Real.exp M ≤ D) : r≤D^n ∧ r⁻¹≤D^n := by
  have ht := pow_le_pow_left₀ (Real.exp_pos _).le hd n
  rw [←Real.exp_natCast_mul,mul_comm] at ht
  constructor
  · exact ((Real.log_le_iff_le_exp hr).mp ((div_le_iff₀ hn).mp (abs_le.mp hm).2)).trans ht
  apply le_trans _ ht
  rw [←Real.log_le_iff_le_exp (by positivity),Real.log_inv]
  linarith only [(le_div_iff₀ hn).mp (abs_le.mp hm).1]

theorem project_control (h : Cloud L Q I μ C α B) (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0) :
    ∃ D : ℝ, ∀ᶠ i in L, ∀ x∈Q i, 1 + ‖project (u i) x‖ ≤ D := by
  obtain ⟨T,ht,-,-,hu'⟩ := local_parameter hu hv
  have hc : Continuous (fun z : ℂ × ℂ => project z.1 z.2) := by unfold project;fun_prop
  obtain ⟨K,hK⟩ := (ht.prod (isCompact_closedBall (0:ℂ) B)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨1+K,?_⟩
  filter_upwards [h.bound,hu'] with i hb ht'
  intro x hx
  exact add_le_add le_rfl (hK (u i,x) ⟨ht',by simpa using hb x hx⟩)

variable [L.NeBot] [IsFiniteMeasure μ]

theorem control (h : Cloud L Q I μ C α B) (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i in L, Control (Q i).card (u i) (a i) (I i) D := by
  obtain ⟨D,hd⟩ := project_control h hu hv
  obtain ⟨M,-,hm⟩ := (ha.restrict (hs.mono fun _ he => he.sub)).bounded h hf
  obtain ⟨K,-,hk⟩ := ((jac_tracks h hu hv).restrict h.sub).bounded h (h.continuous_at_view hv)
  let d := max (max 1 D) (max (Real.exp M) (Real.exp K))
  have h₁ : 1≤d := (le_max_left ..).trans (le_max_left ..)
  have h₂ : D≤d := (le_max_right ..).trans (le_max_left ..)
  have h₃ : Real.exp M ≤ d := (le_max_left ..).trans (le_max_right ..)
  have h₄ : Real.exp K ≤ d := (le_max_right ..).trans (le_max_right ..)
  refine ⟨d,h₁,?_⟩
  filter_upwards [hd,hm,hk,h.card_pos,h.sub,hs] with i hi hi' hi'' hn hq hc
  have hw x (hx : x∈I i) := exp_pair (norm_pos_iff.mpr (hc.nonzero _ (hc.sub hx))) hn
    (hi' x hx) h₃
  exact ⟨h₁,fun _ hx => (hi _ (hq hx)).trans h₂,fun x hx => (hw x hx).1,fun x hx => (hw x hx).2,
    fun x hx => (exp_pair (norm_pos_iff.mpr (jac_ne hc.nonreal _ _)) hn (hi'' x hx) h₄).2⟩

end Fekete

end Directions
