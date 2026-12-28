module

public import Directions.Rotation.Volterra27Affine

/-!
# The weighted median estimate for an arbitrary atomless slice
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {γ : Measure ℝ} {L : ℝ}

theorem balanced_bound [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ)
    (hbal : mass (γ.restrict (Ioi 0)) = mass (γ.restrict (Iio 0)))
    (hL : 0 < L) (hv : ∀ᵐ x ∂γ, value γ x ≤ L) (ht : TailTests L γ) :
    (69880/45961) * radius γ ≤ L := by
  let p := γ.restrict (Ioi 0)
  let n := γ.restrict (Iio 0)
  let k : NNReal := ⟨(mass γ)⁻¹,inv_nonneg.mpr (mass_pos γ)⟩
  let a := mass γ / L
  let b := -first γ / L
  have hm := mass_pos_of_radius hd
  have hk' : (k : ℝ) = (mass γ)⁻¹ := rfl
  have hk : 0 < (k : ℝ) := inv_pos.mpr hm
  have ha : 0 < a := div_pos hm hL
  have hi := integrable_coordinate hd
  have hc : ∀ᵐ x ∂γ, |a*x+b| ≤ 1 := by
    filter_upwards [hv] with x hx
    rw [show a*x+b = (mass γ*x-first γ)/L by dsimp [a,b]; ring,abs_div,abs_of_pos hL]
    exact (div_le_one hL).mpr ((value_jensen hi x).trans hx)
  have he : n+p = γ := split_at_zero γ
  have hp : ∀ᵐ x ∂p, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hn : ∀ᵐ x ∂n, x < 0 := ae_restrict_mem measurableSet_Iio
  have hs : mass n + mass p = mass γ := (mass_add _ _).symm.trans (congrArg mass he)
  change mass p = mass n at hbal
  have hmp : mass p = mass γ/2 := by linarith only [hs,hbal]
  have hmn : mass n = mass γ/2 := hbal.symm.trans hmp
  obtain ⟨hsf,hdf⟩ := half_moments hi he hp hn
  have hpm : mass (push k a b p) = 1/2 := by
    rw [push_mass,hmp,hk']
    field_simp
  have hnm : mass (push k a b n) = 1/2 := by
    rw [push_mass,hmn,hk']
    field_simp
  have hpf : 2*first (push k a b p) = radius γ / L := by
    rw [push_first (hi.mono_measure Measure.restrict_le_self),hmp,hk']
    dsimp [a,b]
    field_simp
    linarith only [hsf,hdf]
  have hnf : 2*first (push k a b n) = -(radius γ / L) := by
    rw [push_first (hi.mono_measure Measure.restrict_le_self),hmn,hk']
    dsimp [a,b]
    field_simp
    linarith only [hsf,hdf]
  have hL' : k*a*L = 1 := by
    rw [hk']
    dsimp [a]
    field_simp
  have : NullSingletonClass (push k a b p) := push_null ha
  have : NullSingletonClass (push k a b n) := push_null ha
  have h := split_bound (push_pos (k := k) ha hp (ae_restrict_of_ae hc))
    (push_neg (k := k) ha hn (ae_restrict_of_ae hc)) hpm hnm hpf hnf
    (push_tails hk ha hL' ht)
  linarith only [(div_le_iff₀ hL).mp h]

theorem budget_pos [IsFiniteMeasure γ] (hd : 0 < radius γ) (hm : MinAtZero γ)
    (hv : ∀ᵐ x ∂γ, value γ x ≤ L) : 0 < L := by
  have hγ : γ ≠ 0 := by
    intro he
    rw [he,radius,integral_zero_measure] at hd
    exact lt_irrefl _ hd
  have : NeZero γ := ⟨hγ⟩
  obtain ⟨x,hx⟩ := hv.exists
  have hi := integrable_coordinate hd
  have hs := hm x
  have hx' : Integrable (fun u : ℝ => |u-x|) γ := (hi.sub (integrable_const x)).abs
  rw [MeasureTheory.integral_sub hx' hi.abs] at hs
  simp_rw [abs_sub_comm _ x] at hs
  exact hd.trans_le ((sub_nonneg.mp hs).trans hx)

theorem median_bound_exact [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ) (hm : MinAtZero γ)
    (hv : ∀ᵐ x ∂γ, value γ x ≤ L) (ht : TailTests L γ) :
    (69880/45961) * radius γ ≤ L :=
  balanced_bound hd (median_balance (measure_singleton _) hm) (budget_pos hd hm hv) hv ht

/-- A strict margin above 1.5204 for the ratio of the angular density
to the distance moment at a median. -/
theorem median_bound [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ) (hm : MinAtZero γ)
    (hv : ∀ᵐ x ∂γ, value γ x ≤ L) (ht : TailTests L γ) :
    (3801/2500) * radius γ < L := by
  linarith only [median_bound_exact hd hm hv ht,hd]

/-- In particular no separate support or endpoint estimate is needed when
all disjoint bounded open intervals can be tested. -/
theorem interval_bound [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ) (hm : MinAtZero γ) (ht : IntervalTests L γ) :
    (69880/45961) * radius γ ≤ L :=
  median_bound_exact hd hm (cap_of_intervals hd ht) (tails_of_intervals hd ht)

end Directions.Volterra
