module

public import Lift30.Local.LocalVariation
/-!
# Normalized vertical differences and clock marks are slowly varying

The auxiliary mark space can be any metric compactification with a
uniformly continuous inclusion. The tests are bounded and uniformly
continuous in the joint variables.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Z]
    {l : Filter ι} {R : ℕ} {N : ι → ℕ} {D : ι → ℝ}
    {Y S : ℤ → E} {η : E → Z}

def stepSize (Y : ℤ → E) (i : ℤ) : ℝ := dist (Y (i+1)) (Y i)

def normalizedClock (S : ℤ → E) (N : ℕ) (D : ℝ) (i : ℤ) : ℝ × E :=
  ((i:ℝ)/N,D⁻¹ • S i)

def normalizedDifference (Y : ℤ → E) (N : ℕ) (D : ℝ) (i j : ℤ) : (ℝ × ℝ) × E :=
  (((i:ℝ)/N,(j:ℝ)/N),D⁻¹ • (Y j-Y i))

theorem rank_unit_distance (N : ℕ) (i : ℤ) :
    dist (((i+1:ℤ):ℝ)/N) ((i:ℝ)/N) = 1/(N:ℝ) := by
  rw [Real.dist_eq,← sub_div,Int.cast_add,Int.cast_one,add_sub_cancel_left,
    abs_of_nonneg (by positivity)]

theorem normalizedClock_step (S : ℤ → E) (N : ℕ) {D : ℝ} (hd : 0 ≤ D) (i : ℤ) :
    dist (normalizedClock S N D (i+1)) (normalizedClock S N D i) =
      max (1/(N:ℝ)) (|stepSize S i|/D) := by
  simp only [normalizedClock,Prod.dist_eq,rank_unit_distance,dist_smul₀,
    Real.norm_eq_abs,abs_inv,abs_of_nonneg hd,stepSize,abs_of_nonneg dist_nonneg,← div_eq_inv_mul]

theorem normalizedDifference_step_left (Y : ℤ → E) (N : ℕ) {D : ℝ}
    (hd : 0 ≤ D) (i j : ℤ) :
    dist (normalizedDifference Y N D (i+1) j) (normalizedDifference Y N D i j) =
      max (1/(N:ℝ)) (|stepSize Y i|/D) := by
  simp only [normalizedDifference,Prod.dist_eq,rank_unit_distance,dist_self,
    max_eq_left (show 0 ≤ 1/(N:ℝ) by positivity),dist_smul₀,dist_sub_left,
    Real.norm_eq_abs,abs_inv,abs_of_nonneg hd,stepSize,abs_of_nonneg dist_nonneg,← div_eq_inv_mul]

theorem normalizedDifference_step_right (Y : ℤ → E) (N : ℕ) {D : ℝ}
    (hd : 0 ≤ D) (i j : ℤ) :
    dist (normalizedDifference Y N D i (j+1)) (normalizedDifference Y N D i j) =
      max (1/(N:ℝ)) (|stepSize Y j|/D) := by
  simp only [normalizedDifference,Prod.dist_eq,rank_unit_distance,dist_self,
    max_eq_right (show 0 ≤ 1/(N:ℝ) by positivity),dist_smul₀,dist_sub_right,
    Real.norm_eq_abs,abs_inv,abs_of_nonneg hd,stepSize,abs_of_nonneg dist_nonneg,← div_eq_inv_mul]

theorem MeanTight.clock {ψ : ℝ × Z → ℝ} (hs : MeanTight l N R (stepSize S))
    (ht : Tendsto N l atTop) (hd : Tendsto D l atTop) (hη : UniformContinuous η)
    (hc : UniformContinuous ψ) {B : ℝ} (hb : 0 < B) (hψ : ∀ x, |ψ x| ≤ B) :
    SlowWeight l N R (fun n i => ψ ((i:ℝ)/N n,η ((D n)⁻¹ • S i))) := by
  let φ (x : ℝ × E) := ψ (x.1,η x.2)
  have hφ : UniformContinuous φ := hc.comp (uniformContinuous_fst.prodMk
    (hη.comp uniformContinuous_snd))
  refine SlowWeight.of_control (q := fun n => normalizedClock S (N n) (D n)) hφ hb
    (fun _ => hψ _) ht hd hs ?_
  filter_upwards [hd.eventually (eventually_ge_atTop 0)] with n hn
  exact fun i => (normalizedClock_step _ _ hn i).le

def differenceWeight (ψ : (ℝ × ℝ) × Z → ℝ) (η : E → Z) (Y : ℤ → E)
    (N : ι → ℕ) (D : ι → ℝ) (n : ι) (i j : ℤ) : ℝ :=
  ψ (((i:ℝ)/N n,(j:ℝ)/N n),η ((D n)⁻¹ • (Y j-Y i)))

theorem MeanTight.difference {ψ : (ℝ × ℝ) × Z → ℝ} (hs : MeanTight l N R (stepSize Y))
    (ht : Tendsto N l atTop) (hd : Tendsto D l atTop) (hη : UniformContinuous η)
    (hc : UniformContinuous ψ) {B : ℝ} (hb : 0 < B) (hψ : ∀ x, |ψ x| ≤ B) :
    SlowFamily l N R (differenceWeight ψ η Y N D) ∧
      SlowFamily l N R (fun n j i => differenceWeight ψ η Y N D n i j) := by
  let φ (x : (ℝ × ℝ) × E) := ψ (x.1,η x.2)
  have hφ : UniformContinuous φ := hc.comp (uniformContinuous_fst.prodMk
    (hη.comp uniformContinuous_snd))
  constructor
  · refine SlowFamily.of_control (q := fun n => normalizedDifference Y (N n) (D n)) hφ hb
      (fun _ => hψ _) ht hd hs ?_
    filter_upwards [hd.eventually (eventually_ge_atTop 0)] with n hn
    exact fun i j => (normalizedDifference_step_left _ _ hn i j).le
  refine SlowFamily.of_control (q := fun n j i => normalizedDifference Y (N n) (D n) i j) hφ hb
    (fun _ => hψ _) ht hd hs ?_
  filter_upwards [hd.eventually (eventually_ge_atTop 0)] with n hn
  exact fun j i => (normalizedDifference_step_right _ _ hn i j).le

theorem MeanTight.factor {ψ : (ℝ × ℝ) × Z → ℝ} (hs : MeanTight l N R (stepSize Y))
    (ht : Tendsto N l atTop) (hd : Tendsto D l atTop) (hη : UniformContinuous η)
    (hc : Continuous ψ) (hk : HasCompactSupport ψ)
    {A B a b : ℝ} {f g : ℤ → ℝ}
    (ha : 0 ≤ A) (hf : ∀ i, |f i| ≤ A) (hb : 0 < B) (hg : ∀ i, |g i| ≤ B)
    (h₁ : BlockCentered l N R (fun i => f i-a)) (h₂ : BlockCentered l N R (fun i => g i-b)) :
    Tendsto (fun n => squareMean R (N n) (fun i j => differenceWeight ψ η Y N D n i j*f i*g j)-
      (a*b)*squareMean R (N n) (differenceWeight ψ η Y N D n)) l (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := (hk.isCompact_range hc).isBounded.exists_pos_norm_le
  obtain ⟨hw,hw'⟩ := hs.difference ht hd hη (hk.uniformContinuous_of_continuous hc) hC
    (fun x => by simpa only [Real.norm_eq_abs] using hbound _ (mem_range_self x))
  exact hw.factor hw' ht ha hf hb hg h₁ h₂

end Directions.BandGap.Lift
