module

public import Addenda.Asymptotics.Escape28Moments

/-!
# Distances on an actual interval cut from the quadratic chord measure

The coordinate here is depth in [0,2]. The centre is 1.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {W a b r z x : ℝ}

def weighted (W : ℝ) := (volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (density W x)

def law (W a b : ℝ) := (weighted W).restrict (Ioc a b)

def chord (W : ℝ) := law W 0 2

instance finite_law (W a b : ℝ) : IsFiniteMeasure (law W a b) := by
  unfold law weighted
  rw [restrict_withDensity measurableSet_Ioc]
  apply isFiniteMeasure_withDensity_ofReal
  have hd : Continuous (density W) := by unfold density; fun_prop
  have hi : Integrable (density W) (volume.restrict (Ioc a b)) :=
    (hd.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact hi.hasFiniteIntegral

instance finite_chord (W : ℝ) : IsFiniteMeasure (chord W) := finite_law _ _ _

theorem law_add (W : ℝ) (hx : a ≤ x) (hx' : x ≤ b) :
    law W a b = law W a x + law W x b := by
  unfold law
  rw [← Ioc_union_Ioc_eq_Ioc hx hx',Measure.restrict_union (by
    exact Set.disjoint_left.mpr fun p hp hq => hq.1.not_ge hp.2) measurableSet_Ioc]

theorem law_mem (W a b : ℝ) : ∀ᵐ x ∂law W a b, x ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc

theorem law_int (f : ℝ → ℝ) (hf : Continuous f) (W a b : ℝ) : Integrable f (law W a b) := by
  have he : ∀ᵐ x ∂law W a b, x ∈ Icc a b :=
    (law_mem W a b).mono fun _ hx => Ioc_subset_Icc_self hx
  have hi := hf.continuousOn.integrableOn_compact (μ := law W a b) (K := Icc a b) isCompact_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem he] at hi

theorem law_integral (h : W ∈ Icc (0:ℝ) 1) (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x, f x ∂law W a b) = ∫ x in a..b, density W x*f x := by
  unfold law weighted
  rw [restrict_withDensity measurableSet_Ioc,
    integral_withDensity_eq_integral_toReal_smul (by unfold density; fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le hab]
  simp only [ENNReal.toReal_ofReal (dens_nonneg h _),smul_eq_mul]

theorem primitive (h : W ∈ Icc (0:ℝ) 1) (hab : a ≤ b) (f F : ℝ → ℝ)
    (hf : Continuous f) (hd : ∀ x, HasDerivAt F (density W x*f x) x) :
    (∫ x, f x ∂law W a b) = F b-F a := by
  rw [law_integral h hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by unfold density; fun_prop) _ _)

theorem law_mass (h : W ∈ Icc (0:ℝ) 1) (hab : a ≤ b) : mass (law W a b) = H W b-H W a := by
  have hh := primitive h hab (fun _ => 1) (H W) continuous_const (fun x => by simpa using dH W x)
  simpa only [integral_const,smul_eq_mul,mul_one,mass] using hh

theorem law_first (h : W ∈ Icc (0:ℝ) 1) (hab : a ≤ b) :
    first (law W a b) = (H W b-H W a)-(A W b-A W a) := by
  unfold first
  rw [primitive h hab _ (fun x => H W x - A W x) continuous_id' (fun x => by
    convert! (dH W x).sub (dA W x) using 1
    ring)]
  ring

theorem value_right {μ : Measure ℝ} [IsFiniteMeasure μ] (hi : Integrable (fun y => y) μ)
    (hx : ∀ᵐ y ∂μ, y ≤ x) : Slab.value μ x = mass μ*x-first μ := by
  unfold Slab.value first mass
  rw [integral_congr_ae (f := fun y => |x-y|) (g := fun y => x-y)
    (hx.mono (fun _ hy => abs_of_nonneg (sub_nonneg.mpr hy))),
    integral_sub (integrable_const _) hi,integral_const,smul_eq_mul]

theorem value_left {μ : Measure ℝ} [IsFiniteMeasure μ] (hi : Integrable (fun y => y) μ)
    (hx : ∀ᵐ y ∂μ, x ≤ y) : Slab.value μ x = first μ-mass μ*x := by
  unfold Slab.value first mass
  rw [integral_congr_ae (f := fun y => |x-y|) (g := fun y => y-x)
    (hx.mono (fun _ hy => (abs_sub_comm ..).trans (abs_of_nonneg (sub_nonneg.mpr hy)))),
    integral_sub hi (integrable_const _),integral_const,smul_eq_mul]

def pot (W a b x : ℝ) :=
  (2*A W x - A W a - A W b) - (1-x)*(2*H W x-H W a-H W b)

theorem law_value (h : W ∈ Icc (0:ℝ) 1) (hx : a ≤ x) (hx' : x ≤ b) :
    Slab.value (law W a b) x = pot W a b x := by
  rw [law_add W hx hx']
  have he : Slab.value (law W a x+law W x b) x =
      Slab.value (law W a x) x+Slab.value (law W x b) x :=
    integral_add_measure (law_int _ (by fun_prop) ..) (law_int _ (by fun_prop) ..)
  rw [he,value_right (law_int _ continuous_id' ..) ((law_mem ..).mono (fun _ hy => hy.2)),
    value_left (law_int _ continuous_id' ..) ((law_mem ..).mono (fun _ hy => hy.1.le)),
    law_first h hx,law_first h hx',law_mass h hx,law_mass h hx']
  unfold pot
  ring

end Directions.BandGap.Escape28.Radial
