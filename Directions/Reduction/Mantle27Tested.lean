module

public import Directions.Reduction.Mantle27Balance
public import Directions.Reduction.Mantle27Smooth
public import Directions.Reduction.Mantle27Projection

/-!
# Addition and splitting of the signed recovery estimates
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {u v p q f g k : ℝ → ℝ} {A B h : ℝ} {μ ν σ : Measure ℝ}

/-- The operator acts absolutely on `u`, and `p` cancels its main term. -/
structure Tested (h : ℝ) (u p : ℝ → ℝ) (A : ℝ) : Prop where
  valid : Integrable (action (reciprocal h) u) (volume.prod volume)
  integrable : Integrable p
  bound : (∫ x, |flux volume (reciprocal h) u x + p x|) ≤ A

theorem Tested.add (hu : Tested h u p A) (hv : Tested h v q B) :
    Tested h (fun x => u x + v x) (fun x => p x + q x) (A+B) := by
  have he (z : ℝ × ℝ) : action (reciprocal h) (fun x => u x + v x) z =
     action (reciprocal h) u z + action (reciprocal h) v z := by
    unfold action
    ring
  have hii : Integrable (action (reciprocal h) (fun x => u x + v x)) (volume.prod volume) :=
    (hu.valid.add hv.valid).congr (ae_of_all _ fun z => (he z).symm)
  have hi₁ := (integrable_flux hu.valid).add hu.integrable
  have hi₂ := (integrable_flux hv.valid).add hv.integrable
  have hi₃ := (integrable_flux hii).add (hu.integrable.add hv.integrable)
  refine ⟨hii,hu.integrable.add hv.integrable,?_⟩
  calc
    _ ≤ ∫ x, |flux volume (reciprocal h) u x + p x| +
        |flux volume (reciprocal h) v x + q x| := by
      apply integral_mono_ae hi₃.abs (hi₁.abs.add hi₂.abs)
      filter_upwards [hu.valid.prod_right_ae,hv.valid.prod_right_ae] with x hx hy
      have h₀ : flux volume (reciprocal h) (fun z => u z + v z) x =
          flux volume (reciprocal h) u x + flux volume (reciprocal h) v x := by
        change (∫ y, action (reciprocal h) (fun z => u z + v z) (x,y)) =
          (∫ y, action (reciprocal h) u (x,y)) + ∫ y, action (reciprocal h) v (x,y)
        simp_rw [he]
        exact integral_add hx hy
      simp only [Pi.add_apply,h₀]
      rw [add_add_add_comm]
      exact abs_add_le _ _
    _ ≤ _ := by
      have h₁ : Integrable (fun x => |flux volume (reciprocal h) u x + p x|) := hi₁.abs
      have h₂ : Integrable (fun x => |flux volume (reciprocal h) v x + q x|) := hi₂.abs
      rw [integral_add h₁ h₂]
      exact add_le_add hu.bound hv.bound

theorem tested_smooth (hh : 0 < h) (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (k x) x) (hk : Continuous k)
    (hi : Integrable f) (ik : Integrable k) :
    Tested h f 0 (4 * (∫ x, ‖f x‖) + ∫ x, ‖k x‖) := by
  have hm := (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).measurable
  refine ⟨integrable_action hh hm (increment_of_integrable h hm hi),integrable_zero _ _ _,?_⟩
  simpa only [Pi.zero_apply,add_zero] using smooth_flux_bound hh hf hg hk hi ik

theorem Balanced.tested [SFinite μ] (hb : Balanced μ f) (hh : 0 < h) :
    Tested h (logPotential μ f) 0 (profileMass * ∫ y, |f y| ∂μ) := by
  refine ⟨hb.action_integrable hh,integrable_zero _ _ _,?_⟩
  refine le_trans ?_ (smear_bound hh hb.measurable hb.integrable)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hb.flux_eq hh] with x hx
  simp only [Pi.zero_apply,add_zero,hx,abs_neg]

variable {ρ : ℝ → ℝ} [SFinite ν]

theorem smear_split (hh : 0 < h) (hf : Measurable f) (hi : Integrable f ν)
    (hρ : Measurable ρ) (hn : 0 ≤ᵐ[volume] ρ)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) + σ) :
    smear ν h f =ᵐ[volume] fun x =>
      smear volume h (fun y => f y * ρ y) x + smear σ h f x := by
  have ha : ∀ᵐ y : ℝ, ENNReal.ofReal (ρ y) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  filter_upwards [(smear_joint hh hf hi).prod_right_ae] with x hx
  change Integrable (fun y => smearKernel h x y * f y) ν at hx
  rw [hν] at hx
  have h₁ := hx.mono_measure (Measure.le_add_right le_rfl)
  have h₂ := hx.mono_measure (Measure.le_add_left le_rfl)
  unfold smear
  rw [hν,integral_add_measure h₁ h₂,
    integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal ha]
  congr 1
  apply integral_congr_ae
  filter_upwards [hn] with y hy
  rw [smul_eq_mul,ENNReal.toReal_ofReal hy]
  ring

theorem Balanced.tested_ac [SFinite σ] (hb : Balanced ν f) (hh : 0 < h)
    (hρ : Measurable ρ) (hn : 0 ≤ᵐ[volume] ρ)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) + σ) :
    Tested h (logPotential ν f) (smear volume h (fun y => f y * ρ y))
      (profileMass * ∫ y, |f y| ∂σ) := by
  have h₀ := (split_density hb.integrable hρ hn hν).1
  have hσ : σ ≤ ν := by
    rw [hν]
    exact Measure.le_add_left le_rfl
  refine ⟨hb.action_integrable hh,smear_integrable hh (hb.measurable.mul hρ) h₀,?_⟩
  refine le_trans ?_ (smear_bound hh hb.measurable (hb.integrable.mono_measure hσ))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hb.flux_eq hh,smear_split hh hb.measurable hb.integrable hρ hn hν]
    with x hx hx'
  simp only [hx,hx',neg_add_rev,add_assoc,neg_add_cancel,add_zero,abs_neg]

end Directions.Mantle
