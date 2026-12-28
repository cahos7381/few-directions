module

public import Directions.Reduction.Mantle27Window
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# First and second symmetric differences in real L¹
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {f g k : ℝ → ℝ}

private abbrev unitWindow : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

private def path (g : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) := g (p.1 + p.2*t) * t

private theorem path_integral (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (t x : ℝ) :
    (∫ s, path g t (x,s) ∂unitWindow) = f (x+t) - f x := by
  have hd (s : ℝ) : HasDerivAt (fun z => f (x + z*t)) (g (x + s*t) * t) s := by
    have hs := ((hasDerivAt_id' s).mul_const t).const_add x
    rw [one_mul] at hs
    exact (hf _).comp s hs
  have hi : IntervalIntegrable (fun z => g (x+z*t)*t) volume 0 1 :=
    (show Continuous (fun z => g (x+z*t)*t) by fun_prop).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi
  rw [intervalIntegral.integral_of_le zero_le_one,one_mul,zero_mul,add_zero] at h
  exact h

private theorem path_norm (g : ℝ → ℝ) (t s : ℝ) :
    (∫ x, ‖path g t (x,s)‖) = (∫ x, ‖g x‖) * |t| := by
  simp only [path,norm_mul,integral_mul_const,integral_add_right_eq_self (fun z => ‖g z‖),
    Real.norm_eq_abs t]

private theorem path_integrable (hg : Continuous g) (ig : Integrable g) (t : ℝ) :
    Integrable (path g t) (volume.prod unitWindow) := by
  have hm : Continuous (path g t) := by unfold path; fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun s => (ig.comp_add_right (s*t)).mul_const t
  simp_rw [path_norm]
  exact integrable_const _

theorem difference_estimate (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (ig : Integrable g) (t : ℝ) :
    Integrable (fun x => f (x+t) - f x) ∧
      (∫ x, ‖f (x+t) - f x‖) ≤ (∫ x, ‖g x‖) * |t| := by
  have hi := path_integrable hg ig t
  have he : (fun x => f (x+t) - f x) =
      (fun x => ∫ s, path g t (x,s) ∂unitWindow) := funext fun x =>
    (path_integral hf hg t x).symm
  have h₀ : Integrable (fun x => f (x+t) - f x) := he.symm ▸ hi.integral_prod_left
  refine ⟨h₀, ?_⟩
  calc
    _ ≤ ∫ x, ∫ s, ‖path g t (x,s)‖ ∂unitWindow := by
      apply integral_mono h₀.norm hi.norm.integral_prod_left
      intro x
      change ‖f (x+t)-f x‖ ≤ _
      rw [← path_integral hf hg t x]
      exact norm_integral_le_integral_norm _
    _ = ∫ p, ‖path g t p‖ ∂volume.prod unitWindow := (integral_prod _ hi.norm).symm
    _ = _ := by
      rw [integral_prod_symm _ hi.norm]
      simp only [path_norm,unitWindow,integral_const,measureReal_restrict_apply_univ,
        Real.volume_real_Ioc]
      norm_num

def symmetric (f : ℝ → ℝ) (t x : ℝ) := (f x - f (x+t)) + (f x - f (x+ -t))

theorem symmetric_integrable (hi : Integrable f) (t : ℝ) : Integrable (symmetric f t) :=
  (hi.sub' (hi.comp_add_right t)).add (hi.sub' (hi.comp_add_right (-t)))

theorem symmetric_bound (hi : Integrable f) (t : ℝ) :
    (∫ x, ‖symmetric f t x‖) ≤ 4 * ∫ x, ‖f x‖ := by
  have h (s : ℝ) : (∫ x, ‖f x - f (x+s)‖) ≤ 2 * ∫ x, ‖f x‖ := by
    have hs := hi.comp_add_right s
    refine (integral_mono (hi.sub' hs).norm (hi.norm.add hs.norm)
      (fun x => norm_sub_le _ _)).trans ?_
    change (∫ x, ‖f x‖ + ‖f (x+s)‖) ≤ _
    rw [integral_add hi.norm hs.norm,integral_add_right_eq_self (fun z => ‖f z‖) s,
      two_mul]
  have h₁ := (hi.sub' (hi.comp_add_right t)).norm
  have h₂ := (hi.sub' (hi.comp_add_right (-t))).norm
  calc
    _ ≤ ∫ x, ‖f x - f (x+t)‖ + ‖f x - f (x+ -t)‖ :=
      integral_mono (symmetric_integrable hi t).norm (h₁.add h₂) fun _ => norm_add_le _ _
    _ ≤ _ := by
      rw [integral_add h₁ h₂]
      linarith only [h t,h (-t)]

theorem symmetric_quadratic (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (k x) x)
    (hk : Continuous k) (ik : Integrable k) (t : ℝ) :
    (∫ x, ‖symmetric f t x‖) ≤ (∫ x, ‖k x‖) * t^2 := by
  let F := fun x => f (x+ -t) - f x
  let G := fun x => g (x+ -t) - g x
  have hd (x : ℝ) : HasDerivAt F (G x) x := by
    have h₀ := (hf _).comp x ((hasDerivAt_id' x).add_const (-t))
    rw [mul_one] at h₀
    exact h₀.sub (hf x)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hG : Continuous G := by unfold G; fun_prop
  obtain ⟨iG,h₀⟩ := difference_estimate hg hk ik (-t)
  have h₁ := (difference_estimate hd hG iG t).2
  rw [abs_neg] at h₀
  have he : symmetric f t = (fun x => F (x+t) - F x) := by
    ext x
    dsimp [symmetric,F]
    rw [add_neg_cancel_right]
    ring
  rw [he]
  refine h₁.trans ?_
  rw [← sq_abs t,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₀ (abs_nonneg _)

end Directions.Mantle
