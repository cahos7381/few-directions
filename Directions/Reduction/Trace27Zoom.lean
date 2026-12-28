module

public import Directions.Reduction.Trace27Levels

/-!
# Ordinary derivatives determine every finite-height transverse blow-up
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {η γ : Measure ℝ} {s b h M T : ℝ} {X Y : Set ℝ}

theorem density_one_side (hd : DensityAt η b M) (c : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * (lineCDF η (b+c*h) - lineCDF η b)) (𝓝[>] 0)
      (𝓝 (M*c)) := by
  have hd' : HasDerivAt (lineCDF η) M (b + c*(0:ℝ)) := by simpa using hd
  have ht := hd'.comp 0 (((hasDerivAt_id' 0).const_mul c).const_add b)
  rw [hasDerivAt_iff_tendsto_slope_zero] at ht
  simpa only [Function.comp_apply,zero_add,mul_zero,add_zero,mul_one,smul_eq_mul] using
    ht.mono_left (nhdsGT_le_nhdsNE _)

theorem density_interval [IsFiniteMeasure η] (hd : DensityAt η b M) (a c : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * η.real (Ioc (b+a*h) (b+c*h))) (𝓝[>] 0)
      (𝓝 (M * volume.real (Ioc a c))) := by
  rw [Real.volume_real_Ioc]
  rcases le_total a c with hc|hc
  · rw [max_eq_left (sub_nonneg.mpr hc),mul_sub]
    apply ((density_one_side hd c).sub (density_one_side hd a)).congr'
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    rw [lineCDF_Ioc (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (le_of_lt hh)))]
    ring
  · rw [max_eq_right (sub_nonpos.mpr hc),mul_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    rw [Ioc_eq_empty_of_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (le_of_lt hh))),
      measureReal_empty,mul_zero]

def zoomPoint (s b h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1,(intercept s p - b)/h)

theorem zoom_measurable (s b h : ℝ) : Measurable (zoomPoint s b h) := by
  unfold zoomPoint intercept
  fun_prop

def zoom (ρ : Measure (ℝ × ℝ)) (s b T h : ℝ) : Measure (ℝ × ℝ) :=
  Real.toNNReal (|h|⁻¹) •
    (ρ.map (zoomPoint s b h)).restrict (univ ×ˢ Ioc (-T) T)

def slabTime (T : ℝ) : Measure ℝ := volume.restrict (Ioc (-T) T)

def flat (γ : Measure ℝ) (T : ℝ) := γ.prod (slabTime T)

instance finite_zoom [IsFiniteMeasure ρ] (s b T h : ℝ) : IsFiniteMeasure (zoom ρ s b T h) := by
  unfold zoom
  infer_instance

instance finite_slabTime (T : ℝ) : IsFiniteMeasure (slabTime T) := by
  unfold slabTime
  infer_instance

instance finite_flat [IsFiniteMeasure γ] (T : ℝ) : IsFiniteMeasure (flat γ T) := by
  unfold flat
  infer_instance

theorem horizon_clip (hy : Horizon Y) (T : ℝ) :
    ∃ a c : ℝ, Y ∩ Ioc (-T) T = Ioc a c := by
  rcases hy with rfl|⟨a,c,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · exact ⟨-T,T,univ_inter _⟩
  · exact ⟨_,_,Ioc_inter_Ioc⟩
  · rw [inter_comm]
    exact ⟨_,_,Ioc_inter_Iic _ _ _⟩
  · rw [inter_comm]
    exact ⟨_,_,Ioc_inter_Ioi⟩

theorem zoom_apply (ρ : Measure (ℝ × ℝ)) (s b T : ℝ) (hh : 0 < h)
    {A : Set (ℝ × ℝ)} (ha : MeasurableSet A) :
    (zoom ρ s b T h).real A =
      h⁻¹ * ρ.real (zoomPoint s b h ⁻¹' (A ∩ (univ ×ˢ Ioc (-T) T))) := by
  unfold zoom
  rw [measureReal_nnreal_smul_apply,measureReal_restrict_apply ha]
  rw [Real.coe_toNNReal _ (by positivity)]
  unfold Measure.real
  rw [abs_of_pos hh,Measure.map_apply (zoom_measurable _ _ _)
    (ha.inter (MeasurableSet.univ.prod measurableSet_Ioc))]

theorem zoom_rectangle (ρ : Measure (ℝ × ℝ)) (s b : ℝ) (hh : 0 < h)
    (hx : Horizon X) (hy : Horizon Y) {a c : ℝ} (he : Y ∩ Ioc (-T) T = Ioc a c) :
    (zoom ρ s b T h).real (X ×ˢ Y) =
      h⁻¹ * (projected ρ s X).real (Ioc (b+a*h) (b+c*h)) := by
  rw [zoom_apply ρ _ _ _ hh (hx.meas.prod hy.meas),prod_inter_prod,inter_univ,he]
  unfold projected Measure.real
  rw [Measure.map_apply (intercept_measurable _) measurableSet_Ioc,
    Measure.restrict_apply (intercept_measurable _ measurableSet_Ioc),inter_comm]
  congr 3
  ext p
  change (p.1 ∈ X ∧ a < (intercept s p-b)/h ∧ (intercept s p-b)/h ≤ c) ↔
    p.1 ∈ X ∧ b+a*h < intercept s p ∧ intercept s p ≤ b+c*h
  rw [lt_div_iff₀ hh,div_le_iff₀ hh]
  apply and_congr_right
  intro _
  constructor <;> intro hz <;> constructor <;> linarith only [hz.1,hz.2]

def planeMasks := rationalMasks.prod rationalMasks

theorem OrdinarySlice.zoom_limit [IsFiniteMeasure ρ] (ho : OrdinarySlice ρ s b γ) (T : ℝ) :
    MaskLimit planeMasks (zoom ρ s b T) (𝓝[>] 0) (flat γ T) := by
  rintro _ ⟨X,hx,Y,hy,rfl⟩
  obtain ⟨a,c,he⟩ := horizon_clip hy T
  change Tendsto (fun h => (zoom ρ s b T h).real (X ×ˢ Y)) _ (𝓝 ((flat γ T).real (X ×ˢ Y)))
  rw [flat,measureReal_prod_prod,slabTime,measureReal_restrict_apply (Horizon.meas hy),he]
  apply (density_interval (ho X hx) a c).congr'
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  exact (zoom_rectangle ρ s b hh hx hy he).symm

end Trace
end Directions
