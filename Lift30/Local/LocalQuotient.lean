/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalMoving

/-!
# Field-valued rescaling of the clock and the vertical coordinate

Both samples are divided by the same field element. The assertion
therefore applies to non-Archimedean fields as well.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι E Z : Type*} [NormedField E] [MetricSpace Z]
    {l : Filter ι} {N : ι → ℕ} {B : ι → E} {Y S : ℤ → E}
    {η : E → Z} {pole : Z}

def clockQuot (η : E → Z) (B : ι → E) (S : ℤ → E) (n : ι) (i : ℤ) : Z :=
  η ((B n)⁻¹ * S i)

def verticalQuot (η : E → Z) (B : ι → E) (Y : ℤ → E) (n : ι) (p : ℤ × ℤ) : Z :=
  η ((B n)⁻¹ * (Y p.2-Y p.1))

theorem dist_quot (b x y : E) :
    dist (b⁻¹*x) (b⁻¹*y) = dist x y / ‖b‖ := by
  rw [dist_eq_norm,← mul_sub,norm_mul,norm_inv,dist_eq_norm,div_eq_inv_mul]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {c : ℕ → X}
    {μ : Measure X} {ν : Measure (X × X)}

theorem CenteredMarks.quot_hats [SFinite μ] {p : ℤ → X}
    (h : CenteredMarks c μ l N p) (ht : Tendsto N l atTop)
    (hd : Tendsto (fun n => ‖B n‖) l atTop) (hη : UniformContinuous η)
    (hy : ∀ R, MeanTight l N R (stepSize Y)) (R : ℕ) :
    HatCancellation c (μ.prod μ) l N R
      (gridMark N (fun n i j => verticalQuot η B Y n (i,j)))
      (fun i j => (p i,p j)) (fun _ _ => 1) := by
  intro n t ψ hc hk
  obtain ⟨C,hC,hb⟩ := (hk.isCompact_range hc).isBounded.exists_pos_norm_le
  let φ (x : (ℝ × ℝ) × E) := ψ (x.1,η x.2)
  let q (n : ι) (i j : ℤ) := (((i:ℝ)/N n,(j:ℝ)/N n),(B n)⁻¹*(Y j-Y i))
  have hφ : UniformContinuous φ := (hk.uniformContinuous_of_continuous hc).comp
    (uniformContinuous_fst.prodMk (hη.comp uniformContinuous_snd))
  have hbound (x) : |φ x| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact hb _ (mem_range_self _)
  have hw := SlowFamily.of_control (q := q) hφ hC hbound ht hd (hy R)
  have hw' := SlowFamily.of_control (q := fun n j i => q n i j) hφ hC hbound ht hd (hy R)
  have hl : ∀ᶠ n in l, ∀ i j, dist (q n (i+1) j) (q n i j) ≤
      max (1/(N n:ℝ)) (|stepSize Y i|/‖B n‖) := by
    refine Eventually.of_forall fun n i j => ?_
    simp only [q,Prod.dist_eq,rank_unit_distance,dist_self,dist_quot,dist_sub_left,
      max_eq_left (show 0 ≤ 1/(N n:ℝ) by positivity),stepSize,abs_of_nonneg dist_nonneg,le_refl]
  have hr : ∀ᶠ n in l, ∀ j i, dist (q n i (j+1)) (q n i j) ≤
      max (1/(N n:ℝ)) (|stepSize Y j|/‖B n‖) := by
    refine Eventually.of_forall fun n j i => ?_
    simp only [q,Prod.dist_eq,rank_unit_distance,dist_self,dist_quot,dist_sub_right,
      max_eq_right (show 0 ≤ 1/(N n:ℝ) by positivity),stepSize,abs_of_nonneg dist_nonneg,le_refl]
  have he := (hw hl).factor (hw' hr) ht zero_le_one
    (fun i => markWeight_bound c n t.1 (p i)) zero_lt_one
    (fun j => markWeight_bound c n t.2 (p j)) (h n t.1 R) (h n t.2 R)
  simp only [pairHat,one_mul,integral_prod_mul,← mul_assoc]
  exact he

theorem CenteredCells.quot_hats {m : ℤ → ℤ → X × X} {a : ℤ → ℤ → ℝ}
    (h : CenteredCells c ν l N m a) (ht : Tendsto N l atTop) (B : ι → E)
    (hc : Continuous η) (hlim : Tendsto η (cocompact E) (𝓝 pole))
    (hs : RelativeClock l N S) (ha : ∀ i j, |a i j| ≤ 1) (R : ℕ) :
    HatCancellation c ν l N R (gridMark N (fun n _ j => clockQuot η B S n j)) m a := by
  intro n p ψ hψ hk
  obtain ⟨H,C,hC,hb,hg,hc'⟩ := h n p
  obtain ⟨A,hA,hbound⟩ := (hk.isCompact_range hψ).isBounded.exists_pos_norm_le
  let w (n : ι) (i j : ℤ) := ψ (((i:ℝ)/N n,(j:ℝ)/N n),clockQuot η B S n j)
  have hb' (n : ι) (i j : ℤ) : |w n i j| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact hbound _ (mem_range_self _)
  have hu := Metric.uniformContinuous_iff.mp (hk.uniformContinuous_of_continuous hψ)
  have ht' : Tendsto (fun k => (N k:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp ht
  have hz := (tendsto_const_nhds (x := (1:ℝ))).div_atTop ht'
  have hw : SlowFamily l N R w := by
    apply SlowFamily.of_bad_steps ht hA hb'
    intro ε hε
    obtain ⟨δ,hδ,hmod⟩ := hu ε hε
    refine ⟨fun _ _ => 0,?_,?_⟩
    · simp only [axisMean,Finset.sum_const_zero,zero_div]
      exact tendsto_const_nhds
    filter_upwards [hz.eventually_lt_const hδ] with n hn i j
    rw [mul_zero,add_zero,← Real.dist_eq]
    apply le_of_lt
    apply hmod
    simp only [Prod.dist_eq,rank_unit_distance,dist_self,max_lt_iff]
    exact ⟨⟨hn,hδ⟩,hδ⟩
  have hw' : SlowFamily l N R (fun n j i => w n i j) := by
    apply SlowFamily.of_bad_steps ht hA (fun n j i => hb' n i j)
    intro ε hε
    obtain ⟨δ,hδ,hmod⟩ := hu ε hε
    obtain ⟨b,hb₀,hrel⟩ := compact_relative_modulus hc hlim hδ
    refine ⟨fun _ => relativeBad S b,hs R b hb₀,?_⟩
    filter_upwards [hz.eventually_lt_const hδ] with n hn j i
    by_cases he : stepSize S j ≤ b*‖S j‖
    · rw [relativeBad,ite_eq_left he,mul_zero,add_zero,← Real.dist_eq]
      apply le_of_lt
      apply hmod
      simp only [Prod.dist_eq,rank_unit_distance,dist_self,max_lt_iff]
      refine ⟨⟨hδ,hn⟩,hrel _ _ ?_⟩
      rw [dist_quot,norm_mul,norm_inv,mul_left_comm b,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    rw [relativeBad,ite_eq_right he,mul_one]
    exact (abs_sub _ _).trans ((add_le_add (hb' _ _ _) (hb' _ _ _)).trans
      (le_add_of_nonneg_left hε.le))
  refine hw.column_factor hw' ht zero_le_one (fun i j => ?_) hC hb (hg R) (hc' R)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha i j)).trans (pairHat_bound _ _ _ _)

end Directions.BandGap.Lift
