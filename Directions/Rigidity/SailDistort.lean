module

public import Directions.Rigidity.SailMajor

/-!
# Uniform logarithmic loss as the projection approaches the real axis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sail

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}

open Fekete Bearing Canopy Wiring
variable {n m k : ℕ} {u : ℂ → ℂ}

theorem gain_log (hv : v.im≠0) (hk : ‖v‖≤K) :
    Real.log (gain v) ≤ (2*K+1)*light v := by
  have hK := (norm_nonneg _).trans hk
  have hb := abs_pos.mpr hv
  have hu : gain v ≤ (2*K+1)/|v.im| := by
    rw [Frost.gain,le_div_iff₀ hb,add_mul,one_mul,div_mul_cancel₀ _ hb.ne']
    linarith only [(abs_re_le_norm v).trans hk,(abs_im_le_norm v).trans hk]
  have hp : 0<gain v := by unfold Frost.gain;positivity
  apply (Real.log_le_log hp hu).trans
  rw [Real.log_div (by positivity) hb.ne',light]
  nlinarith only [Real.log_le_sub_one_of_pos (show 0<2*K+1 by positivity),
    neg_le_abs (Real.log |v.im|),mul_nonneg hK (abs_nonneg (Real.log |v.im|))]

theorem log_gap (hv : v.im≠0) (hz : y ≠ x) :
    Real.log (gap I x y) ≤ Real.log (gap v x y) + Real.log (gain v) := by
  have hp : 0<gain v := by unfold Frost.gain;positivity
  have hi : 0<gap v x y := gap_pos hv hz.symm
  rw [gap_one,norm_sub_rev,add_comm,← Real.log_mul hp.ne' hi.ne']
  exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) (gain_bound hv x y)

theorem jac_loss (hv : v.im≠0) (ha : A⊆P) (hn : (0:ℝ)<P.card) (x : ℂ) :
    logWeight P (jac A I) x ≤ logWeight P (jac A v) x + Real.log (gain v) := by
  have hi : I.im≠0 := by simp
  have hc : ((A.erase x).card:ℝ) ≤ P.card := by
    exact_mod_cast Finset.card_le_card ((erase_subset x A).trans ha)
  have hg : 0 ≤ Real.log (gain v) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [logWeight,logWeight,jac_log hi,jac_log hv,
    div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  have h := Finset.sum_le_sum (s:=A.erase x) (fun y hy => log_gap (x:=x) hv (mem_erase.mp hy).1)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  exact h.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right hc hg).trans_eq (mul_comm ..)))

theorem bounded_jac [IsFiniteMeasure μ] (h : Cloud atTop Q R μ C α B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop, ∀ x ∈ Q i, -D ≤ logWeight (Q i) (jac (R i) I) x := by
  have hi : I.im≠0 := by simp
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℂ) B).exists_bound_of_continuousOn
    (h.continuous_at_view hi).continuousOn
  refine ⟨|D|+1,by positivity,?_⟩
  have hj := jac_tracks h (tendsto_const_nhds (x:=I)) hi
  filter_upwards [h.bound,hj 1 one_pos] with i hb he x hx
  have hu := hD x (by simpa using hb _ hx)
  rw [Real.norm_eq_abs] at hu
  linarith only [(abs_lt.mp (he x hx)).1,(abs_le.mp hu).1,le_abs_self D]

theorem jac_lower [IsFiniteMeasure μ] (h : Cloud atTop Q R μ C α B) (hk : 0≤K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop, ∀ x ∈ Q i, ∀ v : ℂ, v.im≠0 → ‖v‖≤K →
      -(D*light v) ≤ logWeight (Q i) (jac (R i) v) x := by
  obtain ⟨D,hD,hh⟩ := bounded_jac h
  refine ⟨D+(2*K+1),by positivity,?_⟩
  filter_upwards [hh,h.sub,h.card_pos] with i hi hs hn x hx v hv hw
  rw [add_mul]
  linarith only [hi x hx,jac_loss hv hs hn x,gain_log hv hw,
    mul_le_mul_of_nonneg_left (light_one v) hD]

end Sail

end Directions
