module

public import Lift30.Local.LocalDifferences
public import Lift30.Local.LocalSample
/-!
# Decoupling compact tests of the clock and the space-time cell

Empty cells can be encoded by giving them scalar mark zero. The first
centering removes fluctuations within columns, the second removes the
fluctuations of the column means.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Z]
    {l : Filter ι} {R : ℕ} {N : ι → ℕ} {D : ι → ℝ}
    {S : ℤ → E} {η : E → Z}

def clockGrid (S : ℤ → E) (N : ℕ) (D : ℝ) (i j : ℤ) : (ℝ × ℝ) × E :=
  (((i:ℝ)/N,(j:ℝ)/N),D⁻¹ • S j)

theorem clockGrid_step_left (S : ℤ → E) (N : ℕ) (D : ℝ) (i j : ℤ) :
    dist (clockGrid S N D (i+1) j) (clockGrid S N D i j) = 1/(N:ℝ) := by
  simp only [clockGrid,Prod.dist_eq,rank_unit_distance,dist_self,
    max_eq_left (show 0 ≤ 1/(N:ℝ) by positivity)]

theorem clockGrid_step_right (S : ℤ → E) (N : ℕ) {D : ℝ} (hd : 0 ≤ D) (i j : ℤ) :
    dist (clockGrid S N D i (j+1)) (clockGrid S N D i j) =
      max (1/(N:ℝ)) (|stepSize S j|/D) := by
  simp only [clockGrid,Prod.dist_eq,rank_unit_distance,dist_self,
    max_eq_right (show 0 ≤ 1/(N:ℝ) by positivity),dist_smul₀,Real.norm_eq_abs,
    abs_inv,abs_of_nonneg hd,stepSize,abs_of_nonneg dist_nonneg,← div_eq_inv_mul]

def clockWeight (ψ : (ℝ × ℝ) × Z → ℝ) (η : E → Z) (S : ℤ → E)
    (N : ι → ℕ) (D : ι → ℝ) (n : ι) (i j : ℤ) : ℝ :=
  ψ (((i:ℝ)/N n,(j:ℝ)/N n),η ((D n)⁻¹ • S j))

theorem MeanTight.clock_grid_slow {ψ : (ℝ × ℝ) × Z → ℝ} (hs : MeanTight l N R (stepSize S))
    (ht : Tendsto N l atTop) (hd : Tendsto D l atTop) (hη : UniformContinuous η)
    (hc : UniformContinuous ψ) {B : ℝ} (hb : 0 < B) (hψ : ∀ x, |ψ x| ≤ B) :
    SlowFamily l N R (clockWeight ψ η S N D) ∧
      SlowFamily l N R (fun n j i => clockWeight ψ η S N D n i j) := by
  let φ (x : (ℝ × ℝ) × E) := ψ (x.1,η x.2)
  have hφ : UniformContinuous φ := hc.comp (uniformContinuous_fst.prodMk
    (hη.comp uniformContinuous_snd))
  constructor
  · refine SlowFamily.of_control (q := fun n => clockGrid S (N n) (D n)) hφ hb
      (fun _ => hψ _) ht hd hs (Eventually.of_forall fun n i j => ?_)
    rw [clockGrid_step_left]
    exact le_max_left _ _
  refine SlowFamily.of_control (q := fun n j i => clockGrid S (N n) (D n) i j) hφ hb
    (fun _ => hψ _) ht hd hs ?_
  filter_upwards [hd.eventually (eventually_ge_atTop 0)] with n hn
  exact fun j i => (clockGrid_step_right _ _ hn i j).le

theorem MeanTight.column_factor {ψ : (ℝ × ℝ) × Z → ℝ}
    (hs : MeanTight l N R (stepSize S))
    (ht : Tendsto N l atTop) (hd : Tendsto D l atTop) (hη : UniformContinuous η)
    (hc : Continuous ψ) (hk : HasCompactSupport ψ)
    {A B b : ℝ} {f : ℤ → ℤ → ℝ} {H : ℤ → ℝ}
    (ha : 0 ≤ A) (hf : ∀ i j, |f i j| ≤ A) (hb : 0 ≤ B) (hH : ∀ j, |H j| ≤ B)
    (h₁ : GridCentered l N R (fun i j => f i j-H j))
    (h₂ : BlockCentered l N R (fun j => H j-b)) :
    Tendsto (fun n => squareMean R (N n) (fun i j => clockWeight ψ η S N D n i j*f i j)-
      b*squareMean R (N n) (clockWeight ψ η S N D n)) l (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := (hk.isCompact_range hc).isBounded.exists_pos_norm_le
  obtain ⟨hw,hw'⟩ := hs.clock_grid_slow ht hd hη (hk.uniformContinuous_of_continuous hc) hC
    (fun x => by simpa only [Real.norm_eq_abs] using hbound _ (mem_range_self x))
  exact hw.column_factor hw' ht ha hf hb hH h₁ h₂

end Directions.BandGap.Lift
