module

public import Addenda.Asymptotics.Escape28Bathtub

/-!
# All interval tests for the exact quadratic chord law
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {W a b r z x t L : ℝ} {μ : Measure ℝ}

theorem outside_energy [IsFiniteMeasure μ] (h : μ ≤ chord W)
    (hl : mass (μ.restrict (Ioc 0 a)) = H W z)
    (hr : mass (μ.restrict (Ioc b 2)) = H W z) :
    energy (μ.restrict (Ioc a b)) (μ.restrict (Ioc 0 a)+μ.restrict (Ioc b 2)) =
      mass (μ.restrict (Ioc a b)) * (first (μ.restrict (Ioc b 2))-first (μ.restrict (Ioc 0 a))) := by
  let P := μ.restrict (Ioc 0 a)
  let Q := μ.restrict (Ioc b 2)
  have hp : P ≤ chord W := Measure.restrict_le_self.trans h
  have hq : Q ≤ chord W := Measure.restrict_le_self.trans h
  have he (x : ℝ) (hx : x ∈ Ioc a b) :
      Slab.value (P+Q) x = first Q-first P := by
    have hu : Slab.value (P+Q) x = Slab.value P x+Slab.value Q x :=
      integral_add_measure (zone_int hp _ (by fun_prop)) (zone_int hq _ (by fun_prop))
    have h₁ : ∀ᵐ y ∂P, y ≤ x := (ae_restrict_mem measurableSet_Ioc).mono
      fun y hy => hy.2.trans hx.1.le
    have h₂ : ∀ᵐ y ∂Q, x ≤ y := (ae_restrict_mem measurableSet_Ioc).mono
      fun y hy => hx.2.trans hy.1.le
    rw [hu,value_right (zone_int hp _ continuous_id') h₁,value_left (zone_int hq _ continuous_id') h₂]
    change mass P = _ at hl
    change mass Q = _ at hr
    rw [hl,hr]
    ring
  unfold energy
  rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono he),integral_const,smul_eq_mul]
  rfl

theorem action [IsFiniteMeasure μ] (h : W ∈ Icc (0:ℝ) 1)
    (hs : μ ≤ chord W) (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : mass μ = 2*H W r)
    (ht : 0 < t) (ht' : t ≤ mass μ) :
    ∃ ζ : Measure ℝ, ζ ≤ μ ∧ mass ζ = t ∧
      2*W*(energy ζ (chord W)+energy ζ (μ-ζ)-endpoint W r) ≤ 83/50*t := by
  obtain ⟨z,hz,he⟩ := depth (W := W) hr (show 0 ≤ (mass μ-t)/2 by linarith) (by linarith)
  obtain ⟨a,b,ha,hab,hb,hl,hq,hζ,hsum⟩ := select h hs hz.1 ht (by linarith)
  let ζ := μ.restrict (Ioc a b)
  have hz' : z ≤ 1 := hz.2.trans hr'
  have hm' : t = 2*(H W r-H W z) := by linarith
  have hsub : ζ ≤ law W z (2-z) :=
    (restriction hs).trans (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl)
  have hi := center_max h hz.1 hz.2 hr' hsub (hζ.trans hm')
  have ho : energy ζ (μ-ζ) ≤ 2*t*A W z := by
    have he' : μ-ζ = μ.restrict (Ioc 0 a)+μ.restrict (Ioc b 2) := by
      calc
        _ = μ.restrict (Ioc 0 a)+μ.restrict (Ioc b 2)+ζ-ζ :=
          congrArg (· - ζ) hsum
        _ = _ := Measure.add_sub_cancel
    rw [he',outside_energy hs hl hq,hζ]
    have h₁ := first_lower h ⟨hz.1,hz'⟩ (Measure.restrict_le_self.trans hs) hl
    have h₂ := first_upper h ⟨hz.1,hz'⟩ (Measure.restrict_le_self.trans hs) hq
    linarith only [mul_le_mul_of_nonneg_left h₁ ht.le,mul_le_mul_of_nonneg_left h₂ ht.le]
  refine ⟨ζ,Measure.restrict_le_self,hζ,?_⟩
  have htotal : energy ζ (chord W)+energy ζ (μ-ζ)-endpoint W r ≤ score W r z := by
    rw [hm'] at ho
    unfold score endpoint
    unfold reach at hi
    linarith only [hi,ho]
  apply le_trans (mul_le_mul_of_nonneg_left htotal (mul_nonneg (by norm_num) h.1))
  rw [hm']
  linarith only [symmetric h.1 h.2 hz.1 hz.2 hr']

theorem passes (h : W ∈ Ioc (0:ℝ) 1) (hL : 83/50 ≤ 2*W*L)
    {a b c d : ℝ} (hd : Disjoint (Ioc a b) (Ioc c d))
    (ht : 0 < t)
    (ht' : t ≤ mass ((chord W).restrict (Ioc a b))+mass ((chord W).restrict (Ioc c d))) :
    PassAt L (chord W) ((chord W).restrict (Ioc a b)) ((chord W).restrict (Ioc c d)) t := by
  let P := (chord W).restrict (Ioc a b)
  let Q := (chord W).restrict (Ioc c d)
  have hs : P+Q ≤ chord W := by
    unfold P Q
    rw [← Measure.restrict_union hd measurableSet_Ioc]
    exact Measure.restrict_le_self
  have hW : W ∈ Icc (0:ℝ) 1 := ⟨h.1.le,h.2⟩
  have hu := mass_mono hs
  rw [chord_mass hW] at hu
  obtain ⟨r,hr,he⟩ := depth (W := W) (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 ≤ mass (P+Q)/2 from div_nonneg (mass_pos _) (by norm_num)) (by linarith)
  have hm : mass (P+Q) = 2*H W r := by linarith
  obtain ⟨ζ,hζ,hz,hh⟩ := action hW hs hr.1 hr.2 hm ht (by rwa [mass_add])
  rw [mass_add] at hm
  have hf := pair_floor hW hr.1 hm
  refine ⟨ζ,hζ,hz,?_⟩
  change endpoint W r ≤ (energy P P+energy Q Q)/2 at hf
  have hv : energy ζ (chord W)+energy ζ (P+Q-ζ)-endpoint W r ≤ L*t := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*W by linarith [h.1])
    exact hh.trans ((mul_le_mul_of_nonneg_right hL ht.le).trans_eq (mul_assoc ..))
  change energy ζ (chord W)+energy ζ (P+Q-ζ) ≤ L*t+(energy P P+energy Q Q)/2
  linarith only [hv,hf]

theorem rational (h : W ∈ Ioc (0:ℝ) 1) (hL : 83/50 ≤ 2*W*L) :
    RationalTests L (chord W) := by
  intro a b c d hd q hq
  let P := (chord W).restrict (Ioc (a:ℝ) b)
  let Q := (chord W).restrict (Ioc (c:ℝ) d)
  have hm := add_nonneg (mass_pos P) (mass_pos Q)
  rcases hm.eq_or_lt with he|he
  · refine ⟨0,bot_le,?_,?_⟩
    · change mass 0 = q*(mass P+mass Q)
      rw [← he,mul_zero]
      simp [mass]
    change energy 0 (chord W)+energy 0 (P+Q-0) ≤ L*(q*(mass P+mass Q))+(energy P P+energy Q Q)/2
    rw [← he,mul_zero,mul_zero,zero_add]
    have hzero (ν : Measure ℝ) : energy 0 ν = 0 := by simp [energy]
    rw [hzero,hzero,add_zero]
    exact div_nonneg (add_nonneg (energy_nonneg ..) (energy_nonneg ..)) (by norm_num)
  exact passes h hL hd (mul_pos hq.1 he) (mul_le_of_le_one_left hm hq.2.le)

end Directions.BandGap.Escape28.Radial
