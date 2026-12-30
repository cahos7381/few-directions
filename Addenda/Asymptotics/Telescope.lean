module

public import Addenda.Asymptotics.TelescopeNet
public import Addenda.Asymptotics.Escape28Cascade

/-!
# A mass potential that pays for all centered transitions

The potential of mass m is the self-energy of one extreme segment
of chord mass m / 2. For each transition, charge the decrease in the
potential. This is stronger than charging its entire starting value.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {W L r z u t m : ℝ} {μ P Q : Measure ℝ}

def reserve (W t : ℝ) := endpoint W (Function.invFun (H W) (t/2))

theorem reserve_eq (h : W ∈ Icc (0:ℝ) 1) (hm : m = 2*H W r) :
    reserve W m = endpoint W r := by
  unfold reserve
  rw [show m/2 = H W r by linarith, Function.leftInverse_invFun (H_mono h).injective r]

theorem reserve_zero (h : W ∈ Icc (0:ℝ) 1) : reserve W 0 = 0 := by
  rw [reserve_eq h (r := 0) (by simp [H_zero])]
  norm_num [endpoint,H_zero,M]

theorem reserve_mono (h : W ∈ Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (ht' : t ≤ m) (hm : m ≤ 2*H W 1) :
    reserve W t ≤ reserve W m := by
  obtain ⟨r,hr,hr'⟩ := depth (W := W) (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 ≤ m/2 by linarith) (by linarith)
  obtain ⟨u,hu,hu'⟩ := depth (W := W) hr.1 (show 0 ≤ t/2 by linarith) (by linarith)
  rw [reserve_eq h (r := u) (by linarith), reserve_eq h (r := r) (by linarith)]
  have hp : 0 ≤ price W u := by
    have := price_mono h (show 0 ∈ Ici (0:ℝ) from le_rfl) hu.1 hu.1
    simpa [price,H_zero,A] using this
  exact (le_add_of_nonneg_right
    (mul_nonneg hp (sub_nonneg.mpr ((H_mono h).monotone hu.2)))).trans (tangent h hu.1 hr.1)

theorem reserve_nonneg (h : W ∈ Icc (0:ℝ) 1) (hs : μ ≤ chord W) :
    0 ≤ reserve W (mass μ) := by
  have hh := mass_mono hs
  rw [chord_mass h] at hh
  simpa only [reserve_zero h] using reserve_mono h le_rfl (mass_pos _) hh

theorem reserve_floor (h : W ∈ Icc (0:ℝ) 1) (hs : P+Q ≤ chord W) :
    reserve W (mass (P+Q)) ≤ (energy P P+energy Q Q)/2 := by
  have hh := mass_mono hs
  rw [chord_mass h] at hh
  obtain ⟨r,hr,hr'⟩ := depth (W := W) (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 ≤ mass (P+Q)/2 from div_nonneg (mass_pos _) (by norm_num)) (by linarith)
  have hm : mass (P+Q) = 2*H W r := by linarith
  rw [reserve_eq h hm]
  have hp : P ≤ chord W := (Measure.le_add_right le_rfl).trans hs
  have hq : Q ≤ chord W := (Measure.le_add_left le_rfl).trans hs
  have := isFiniteMeasure_of_le _ hp
  have := isFiniteMeasure_of_le _ hq
  rw [mass_add] at hm
  linarith only [mask_floor h hp hr.1,mask_floor h hq hr.1,congrArg (price W r * ·) hm]

theorem reserve_annulus (h : W ∈ Icc (0:ℝ) 1)
    (hz : 0 ≤ z) (hr : z ≤ r) (hr' : r ≤ 1) :
    reserve W (2*(H W r-H W z)) ≤
      cumulative W z r r - cumulative W z r z := by
  have hp : 0 ≤ H W r-H W z := sub_nonneg.mpr ((H_mono h).monotone hr)
  have h0 : 0 ≤ H W z := by simpa [H_zero] using (H_mono h).monotone hz
  obtain ⟨u,hu,hu'⟩ := depth (W := W) (hz.trans hr) hp (by linarith)
  rw [reserve_eq h (r := u) (by linarith),
    ← law_energy h le_rfl hr le_rfl,self_energy h hr,law_mass h hr]
  have hh := compressed h hz hr (by linarith) hu.1
  rwa [hu',sub_self,mul_zero,add_zero] at hh

theorem step_identity (W r z : ℝ) :
    stepScore W r z = reach W r-reach W z + 4*(H W r-H W z)*A W z -
      endpoint W r + (cumulative W z r r - cumulative W z r z) := by
  unfold stepScore reach cumulative endpoint
  ring

theorem step_bound [IsFiniteMeasure μ] (h : W ∈ Icc (0:ℝ) 1)
    (hs : μ ≤ chord W) (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : mass μ = 2*H W r)
    (ht : 0 < t) (ht' : t ≤ mass μ) :
    let ζ := sliceMiddle μ t
    2*W*(energy ζ (chord W)+energy ζ (μ-ζ)-reserve W (mass μ)+reserve W t) ≤ 83/50*t := by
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
  have hmid : sliceMiddle μ t = ζ := by
    have ha' := hz.1.trans ha
    have hb' : b ≤ 2 := by linarith [hz.1]
    rw [rank_mass _ ha',initial hs] at hl
    rw [rank_mass _ hb',terminal hs] at hq
    exact middle_interval hs ⟨ha',hab.trans hb'⟩ ⟨ha'.trans hab,hb'⟩ (by linarith) (by linarith)
  simp only [hmid]
  have htotal : energy ζ (chord W)+energy ζ (μ-ζ)-reserve W (mass μ)+reserve W t ≤
      stepScore W r z := by
    rw [hm'] at ho
    rw [reserve_eq h hm,hm',step_identity]
    linarith only [hi,ho,reserve_annulus h hz.1 hz.2 hr']
  apply le_trans (mul_le_mul_of_nonneg_left htotal (mul_nonneg (by norm_num) h.1))
  rw [hm']
  linarith only [telescope_symmetric h.1 h.2 hz.1 hz.2 hr']

theorem centered_step (h : W ∈ Ioc (0:ℝ) 1) (hL : 83/50 ≤ 2*W*L)
    (hs : μ ≤ chord W) (ht : 0 ≤ t) (ht' : t ≤ mass μ) :
    let ζ := sliceMiddle μ t
    mass ζ = t ∧
    energy ζ (chord W)+energy ζ (μ-ζ)/2 ≤ 75/83*L*t ∧
    energy ζ (chord W)+energy ζ (μ-ζ) ≤ L*t+reserve W (mass μ)-reserve W t := by
  have := isFiniteMeasure_of_le _ hs
  have hW : W ∈ Icc (0:ℝ) 1 := ⟨h.1.le,h.2⟩
  obtain ⟨h₁,h₂,_⟩ := chord_cascade h hL μ hs t ht ht'
  refine ⟨h₁,h₂,?_⟩
  rcases ht.eq_or_lt with he|he
  · rw [← he,middle_zero,reserve_zero hW]
    simpa [energy] using reserve_nonneg hW hs
  have hu := mass_mono hs
  rw [chord_mass hW] at hu
  obtain ⟨r,hr,hr'⟩ := depth (W := W) (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 ≤ mass μ/2 from div_nonneg (mass_pos _) (by norm_num)) (by linarith)
  have hm : mass μ = 2*H W r := by linarith
  have hpos : 0 < 2*W := by linarith [h.1]
  apply le_of_mul_le_mul_left _ hpos
  linarith only [step_bound hW hs hr.1 hr.2 hm he ht', mul_le_mul_of_nonneg_right hL ht]

theorem centered_chain (h : W ∈ Ioc (0:ℝ) 1) (hL : 83/50 ≤ 2*W*L)
    (μ : ℕ → Measure ℝ) (h₀ : μ 0 ≤ chord W) (n : ℕ)
    (hs : ∀ i < n, mass (μ (i+1)) ≤ mass (μ i) ∧
      μ (i+1) = sliceMiddle (μ i) (mass (μ (i+1)))) :
    μ n ≤ chord W ∧
    ∑ i ∈ Finset.range n, (energy (μ (i+1)) (chord W)+energy (μ (i+1)) (μ i-μ (i+1)) -
      L*mass (μ (i+1))) ≤ reserve W (mass (μ 0))-reserve W (mass (μ n)) := by
  induction n with
  | zero => simp [h₀]
  | succ k ih =>
    obtain ⟨hsub,hprev⟩ := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    obtain ⟨hle,he⟩ := hs k (Nat.lt_succ_self _)
    refine ⟨he.le.trans ((middle_le _ _).trans hsub),?_⟩
    obtain ⟨_,_,hstep⟩ := centered_step h hL hsub (mass_pos _) hle
    rw [← he] at hstep
    rw [Finset.sum_range_succ]
    linarith only [hprev,hstep]

end Directions.BandGap.Escape28.Radial
