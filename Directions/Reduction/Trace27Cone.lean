module

public import Directions.Reduction.Trace27Zoom

/-!
# First-order mass of the cone seen from an arbitrary point of the central line
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {γ : Measure ℝ} {s b h R T a : ℝ}

theorem real_product_fibers {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set (α × β)} (ha : MeasurableSet A) :
    (μ.prod ν).real A = ∫ x,ν.real (Prod.mk x ⁻¹' A) ∂μ := by
  have hi : Integrable (A.indicator (1 : α × β → ℝ)) (μ.prod ν) :=
    (integrable_const _).indicator ha
  rw [← integral_indicator_one ha,integral_prod _ hi]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  have hs : MeasurableSet (Prod.mk x ⁻¹' A) := ha.preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator_one hs]
  congr 1

def HorizontalBound (ρ : Measure (ℝ × ℝ)) (R : ℝ) : Prop := ∀ᵐ p ∂ρ, |p.1| ≤ R

def cone (a : ℝ) := {z : ℝ × ℝ | |z.2| < |z.1-a|}

def coneAt (s b a h : ℝ) := {p : ℝ × ℝ | |intercept s p-b| < h*|p.1-a|}

def coneMass (ρ : Measure (ℝ × ℝ)) (s b a h : ℝ) := ρ.real (coneAt s b a h)

theorem cone_measurable (a : ℝ) : MeasurableSet (cone a) := by
  unfold cone
  exact measurableSet_lt (by fun_prop) (by fun_prop)

instance diffuse_slabTime (T : ℝ) : NullSingletonClass (slabTime T) := by
  unfold slabTime
  infer_instance

theorem flat_cone_boundary [IsFiniteMeasure γ] (a T : ℝ) :
    flat γ T (frontier (cone a)) = 0 := by
  have hs : frontier (cone a) ⊆ {z : ℝ × ℝ | |z.2| = |z.1-a|} :=
    frontier_lt_subset_eq (by fun_prop) (by fun_prop)
  apply measure_mono_null hs
  rw [flat,Measure.prod_apply (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  have hh (x : ℝ) : slabTime T (Prod.mk x ⁻¹' {z : ℝ × ℝ | |z.2| = |z.1-a|}) = 0 := by
    apply measure_mono_null _ (measure_union_null
      (measure_singleton |x-a|) (measure_singleton (-|x-a|)))
    intro t ht
    change |t| = |x-a| at ht
    rcases le_total 0 t with hp|hn
    · rw [abs_of_nonneg hp] at ht
      exact Or.inl ht
    · rw [abs_of_nonpos hn] at ht
      exact Or.inr (show t = -|x-a| by linarith)
  simp only [hh,lintegral_zero]

theorem flat_cone_mass [IsFiniteMeasure γ] (hg : InBox γ R) (ht : R + |a| ≤ T) :
    (flat γ T).real (cone a) = 2 * ∫ x, |x-a| ∂γ := by
  rw [flat,real_product_fibers _ _ (cone_measurable _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  have he : Prod.mk x ⁻¹' cone a = Ioo (-|x-a|) |x-a| := by
    ext t
    change |t| < |x-a| ↔ -|x-a| < t ∧ t < |x-a|
    exact abs_lt
  have hu := (abs_sub x a).trans ((add_le_add (abs_le.mpr hx) le_rfl).trans ht)
  have hi : Ioo (-|x-a|) |x-a| ⊆ Ioc (-T) T := by
    intro t h
    exact ⟨(neg_le_neg hu).trans_lt h.1,h.2.le.trans hu⟩
  rw [he,slabTime,measureReal_restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left hi,
    Real.volume_real_Ioo,max_eq_left (by linarith [abs_nonneg (x-a)])]
  ring

theorem zoom_cone (hp : HorizontalBound ρ R) (ht : R + |a| ≤ T) (hh : 0 < h) :
    (zoom ρ s b T h).real (cone a) = h⁻¹ * coneMass ρ s b a h := by
  rw [zoom_apply ρ _ _ _ hh (cone_measurable _)]
  congr 1
  apply measureReal_congr
  filter_upwards [hp] with p hx
  have hu := (abs_sub p.1 a).trans ((add_le_add hx le_rfl).trans ht)
  change ((|(intercept s p-b)/h| < |p.1-a|) ∧
      p.1 ∈ (univ:Set ℝ) ∧ (intercept s p-b)/h ∈ Ioc (-T) T) ↔
    |intercept s p-b| < h*|p.1-a|
  have he : |(intercept s p-b)/h| < |p.1-a| ↔ |intercept s p-b| < h*|p.1-a| := by
    rw [abs_div,abs_of_pos hh,div_lt_iff₀ hh,mul_comm]
  constructor
  · exact fun h' => he.mp h'.1
  · intro h'
    have hv := he.mpr h'
    have hw := abs_lt.mp (hv.trans_le hu)
    exact ⟨hv,mem_univ _,hw.1,hw.2.le⟩

theorem cone_limit [IsFiniteMeasure ρ] [IsFiniteMeasure γ]
    (ho : OrdinarySlice ρ s b γ) (hp : HorizontalBound ρ R) (hg : InBox γ R) (a : ℝ) :
    Tendsto (fun h => h⁻¹ * coneMass ρ s b a h) (𝓝[>] 0)
      (𝓝 (2 * ∫ x, |x-a| ∂γ)) := by
  rw [← flat_cone_mass hg (le_refl (R+|a|))]
  apply ((ho.zoom_limit _).continuity_set (flat_cone_boundary _ _)).congr'
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  exact zoom_cone hp le_rfl hh

theorem ordinary_box [IsFiniteMeasure ρ] [IsFiniteMeasure γ]
    (ho : OrdinarySlice ρ s b γ) (hp : HorizontalBound ρ R) : InBox γ R := by
  let X := {x : ℝ | R < |x|}
  have hx : IsOpen X := isOpen_lt continuous_const continuous_abs
  have hn : γ.real X = 0 := by
    by_contra hh
    have h₀ : 0 < γ.real X := lt_of_le_of_ne measureReal_nonneg (Ne.symm hh)
    have ht : 0 < (flat γ 1).real (X ×ˢ univ) := by
      rw [flat,measureReal_prod_prod,slabTime,measureReal_restrict_apply_univ,
        Real.volume_real_Ioc]
      norm_num
      positivity
    obtain ⟨h,hu,hv⟩ := (((ho.zoom_limit 1).lower (hx.prod isOpen_univ) ht).and
      eventually_mem_nhdsWithin).exists
    have hm : MeasurableSet (X ×ˢ (univ : Set ℝ)) := hx.measurableSet.prod MeasurableSet.univ
    rw [zoom_apply _ _ _ _ hv hm] at hu
    have hz : ρ (zoomPoint s b h ⁻¹' ((X ×ˢ univ) ∩ (univ ×ˢ Ioc (-1) 1))) = 0 :=
      measure_mono_null (fun _ hz => not_le.mpr hz.1.1) (ae_iff.mp hp)
    rw [Measure.real,hz,ENNReal.toReal_zero,mul_zero] at hu
    exact (lt_irrefl _ hu)
  have hX := (measureReal_eq_zero_iff).mp hn
  rw [InBox,ae_iff]
  exact measure_mono_null (fun x hx' => lt_of_not_ge fun h => hx' (abs_le.mp h)) hX

end Trace
end Directions
