module

public import Addenda.Asymptotics.Escape28Tests

/-!
# Applying the interval certificate after any positive affine scaling
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {W a b r L D t : ℝ} {μ P Q : Measure ℝ} {k : NNReal}

theorem pass_zero (L : ℝ) (μ P Q : Measure ℝ) : PassAt L μ P Q 0 := by
  refine ⟨0,bot_le,by simp [mass],?_⟩
  have hzero (ν : Measure ℝ) : energy 0 ν = 0 := by simp [energy]
  rw [hzero,hzero,add_zero,mul_zero,zero_add]
  exact div_nonneg (add_nonneg (energy_nonneg ..) (energy_nonneg ..)) (by norm_num)

theorem scaled [IsFiniteMeasure μ] [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hl : k*a*D ≤ L) (hp : PassAt D μ P Q t) :
    PassAt L (push k a b μ) (push k a b P) (push k a b Q) (k*t) := by
  obtain ⟨ζ,hζ,hm,h⟩ := hp
  have : IsFiniteMeasure ζ := isFiniteMeasure_of_le _ hζ
  obtain ⟨hu,he⟩ := push_split (a := a) (b := b) (k := k) hζ
  rw [PassAt,← push_plus]
  refine ⟨push k a b ζ,hu,by rw [push_mass,hm],?_⟩
  rw [he,push_energy _ _ ha,push_energy _ _ ha,push_energy _ _ ha,push_energy _ _ ha]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (k:ℝ)^2*a by positivity),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ (k:ℝ)*t by positivity)]

theorem preimage (ha : 0 < a) (b c d : ℝ) :
    (fun x : ℝ => a*x+b) ⁻¹' Ioc c d = Ioc ((c-b)/a) ((d-b)/a) := by
  ext x
  simp only [Set.mem_preimage,mem_Ioc,div_lt_iff₀ ha,le_div_iff₀ ha,mul_comm x a,
    sub_lt_iff_lt_add,le_sub_iff_add_le]

theorem restrict_push (ha : 0 < a) (c d : ℝ) :
    (push k a b μ).restrict (Ioc c d) =
      push k a b (μ.restrict (Ioc ((c-b)/a) ((d-b)/a))) := by
  unfold push
  rw [Measure.restrict_smul,Measure.restrict_map (affine_measurable _ _) measurableSet_Ioc,preimage ha]

theorem shifted (h : W ∈ Ioc (0:ℝ) 1) (ha : 0 < a)
    (hl : (k:ℝ)*a*(83/50/(2*W)) ≤ L) (b : ℝ) :
    RationalTests L (push k a b (chord W)) := by
  intro x y u v hd q hq
  have hu := hd.preimage (fun x : ℝ => a*x+b)
  rw [preimage ha,preimage ha] at hu
  rw [restrict_push ha,restrict_push ha,push_mass,push_mass]
  let P := (chord W).restrict (Ioc (((x:ℝ)-b)/a) (((y:ℝ)-b)/a))
  let Q := (chord W).restrict (Ioc (((u:ℝ)-b)/a) (((v:ℝ)-b)/a))
  change PassAt _ _ (push k a b P) (push k a b Q) ((q:ℝ)*(k*mass P+k*mass Q))
  rw [← mul_add,mul_left_comm]
  have hm := add_nonneg (mass_pos P) (mass_pos Q)
  apply scaled ha.le (mul_nonneg hq.1.le hm) hl
  rcases hm.eq_or_lt with he|he
  · rw [← he,mul_zero]
    exact pass_zero ..
  exact passes h (by rw [mul_div_cancel₀ _ (by linarith [h.1] : 2*W ≠ 0)])
    hu (mul_pos hq.1 he) (mul_le_of_le_one_left hm hq.2.le)

end Directions.BandGap.Escape28.Radial
