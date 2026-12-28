module

public import Directions.Reduction.Mantle27Sign

/-!
# A symmetric-kernel estimate in total variation
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u g : Ω → ℝ} {c : ℝ} {K : Ω → Ω → ℝ}

/-- Kernel times potential difference, in a form suitable for Fubini. -/
def action (K : Ω → Ω → ℝ) (u : Ω → ℝ) (p : Ω × Ω) : ℝ :=
  K p.1 p.2 * (u p.1 - u p.2)

/-- A symmetric difference operator. The kernel may include any positive scaling. -/
def flux (μ : Measure Ω) (K : Ω → Ω → ℝ) (u : Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, K x y * (u x - u y) ∂μ

variable [SFinite μ]

theorem integrable_flux (h : Integrable (action K u) (μ.prod μ)) :
    Integrable (flux μ K u) μ := h.integral_prod_left

/-- Symmetric positive kernels pair nonnegatively with any choice of the threshold
sign on the contact set. Only the weighted difference is assumed integrable. -/
theorem integral_chooser_flux (hu : Measurable u) (hg : Measurable g) (c : ℝ)
    (hs : ∀ x y, K x y = K y x) (hp : ∀ x y, 0 ≤ K x y)
    (h : Integrable (action K u) (μ.prod μ)) :
    0 ≤ ∫ x, chooser c (u x) (g x) * flux μ K u x ∂μ := by
  let f := fun p : Ω × Ω => chooser c (u p.1) (g p.1) * action K u p
  have hi : Integrable f (μ.prod μ) := by
    refine h.bdd_mul ((chooser_measurable hu hg c).comp measurable_fst).aestronglyMeasurable
      (c := 1) (ae_of_all _ ?_)
    intro p
    exact (Real.norm_eq_abs _).trans_le (chooser_abs c (u p.1) (g p.1)).le
  have hn : 0 ≤ ∫ p, f p + f p.swap ∂μ.prod μ := by
    apply integral_nonneg
    rintro ⟨x,y⟩
    dsimp [f,action]
    rw [hs y x]
    have ht := mul_nonneg (hp x y) (chooser_mono c (u x) (u y) (g x) (g y))
    linarith only [ht]
  have hi' : Integrable (fun p : Ω × Ω => f p.swap) (μ.prod μ) := hi.swap
  rw [integral_add hi hi', integral_prod_swap, integral_prod _ hi] at hn
  have h₀ : 0 ≤ ∫ x, ∫ y, f (x,y) ∂μ ∂μ := by linarith only [hn]
  simp only [f,action,integral_const_mul] at h₀
  exact h₀

theorem Aligned.flux_bound (ha : Aligned μ u g c)
    (hu : Measurable u) (hg : Measurable g) (ig : Integrable g μ)
    (hs : ∀ x y, K x y = K y x) (hp : ∀ x y, 0 ≤ K x y)
    (h : Integrable (action K u) (μ.prod μ)) (a : ℝ) :
    a * (∫ x, |g x| ∂μ) ≤ ∫ x, |flux μ K u x + a * g x| ∂μ := by
  let w := fun x => chooser c (u x) (g x)
  have hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ 1 := ae_of_all _ fun x =>
    (Real.norm_eq_abs _).trans_le (chooser_abs c (u x) (g x)).le
  have iw := (integrable_flux h).bdd_mul (chooser_measurable hu hg c).aestronglyMeasurable hw
  have h₀ := integral_chooser_flux hu hg c hs hp h
  have hg' := ig.abs.const_mul a
  calc
    _ ≤ (∫ x, w x * flux μ K u x ∂μ) + ∫ x, a * |g x| ∂μ := by
      rw [integral_const_mul]
      exact le_add_of_nonneg_left h₀
    _ = ∫ x, w x * flux μ K u x + a * |g x| ∂μ := (integral_add iw hg').symm
    _ ≤ _ := by
      apply integral_mono_ae (iw.add hg') ((integrable_flux h).add (ig.const_mul a)).abs
      filter_upwards [ha.pairing] with x hx
      change w x * g x = |g x| at hx
      change w x * flux μ K u x + a * |g x| ≤ |flux μ K u x + a * g x|
      rw [← hx, mul_left_comm a, ← mul_add]
      apply (le_abs_self _).trans
      rw [abs_mul, show |w x| = 1 from chooser_abs _ _ _, one_mul]

/-- The approximate identity need only converge on the absolutely continuous error.
One may estimate all remaining terms through the residual on the right. -/
theorem Aligned.flux_bound_approx (ha : Aligned μ u g c)
    (hu : Measurable u) (hg : Measurable g) (ig : Integrable g μ)
    (hs : ∀ x y, K x y = K y x) (hp : ∀ x y, 0 ≤ K x y)
    (h : Integrable (action K u) (μ.prod μ)) {w : Ω → ℝ} (iw : Integrable w μ)
    (a : ℝ) :
    a * (∫ x, |g x| ∂μ) ≤
      (∫ x, |flux μ K u x + a * w x| ∂μ) + |a| * ∫ x, |w x - g x| ∂μ := by
  apply (ha.flux_bound hu hg ig hs hp h a).trans
  have iK := integrable_flux h
  have ih := (iK.add (iw.const_mul a)).abs
  have ir := (iw.sub ig).abs.const_mul |a|
  rw [← integral_const_mul]
  refine le_trans ?_ (integral_add ih ir).le
  apply integral_mono (iK.add (ig.const_mul a)).abs (ih.add ir)
  intro x
  change |flux μ K u x + a * g x| ≤ |flux μ K u x + a * w x| + |a| * |w x - g x|
  rw [abs_sub_comm, ← abs_mul]
  apply le_trans _ (abs_add_le _ _)
  exact le_of_eq (congrArg abs (by ring))

theorem Aligned.flux_bound_limit (ha : Aligned μ u g c)
    (hu : Measurable u) (hg : Measurable g) (ig : Integrable g μ)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → Ω → Ω → ℝ} {w : ι → Ω → ℝ} {a R : ℝ}
    (hs : ∀ᶠ t in l, ∀ x y, F t x y = F t y x)
    (hp : ∀ᶠ t in l, ∀ x y, 0 ≤ F t x y)
    (h : ∀ᶠ t in l, Integrable (action (F t) u) (μ.prod μ))
    (iw : ∀ᶠ t in l, Integrable (w t) μ)
    (hw : Tendsto (fun t => ∫ x, |w t x - g x| ∂μ) l (𝓝 0))
    (hr : ∀ᶠ t in l, (∫ x, |flux μ (F t) u x + a * w t x| ∂μ) ≤ R) :
    a * (∫ x, |g x| ∂μ) ≤ R := by
  have ht := (hw.const_mul |a|).const_add R
  rw [mul_zero,add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [hs,hp,h,iw,hr] with t h₁ h₂ h₃ h₄ h₅
  exact (ha.flux_bound_approx hu hg ig h₁ h₂ h₃ h₄ a).trans (add_le_add_left h₅ _)

end Directions.Mantle
