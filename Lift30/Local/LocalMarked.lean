module

public import Lift30.Local.LocalGridIntegral
public import Lift30.Local.LocalWindows
/-!
# The two unmarked grid limits imply the marked limits

On the cell side the mean of each mark test is taken against the
ordered intensity with density equal to the absolute velocity gap.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι E F Z : Type*} {r : CrossingRow}

def CrossingRow.point (r : CrossingRow) (V : ℤ → F) (i : ℤ) := (r.v i,V i)

def CrossingRow.Schedule.cellMarks (q : r.Schedule) (V : ℤ → F) (i j : ℤ) : Marks F :=
  r.marks V (q.pair (i,j))

def CrossingRow.Schedule.occupied (q : r.Schedule) (i j : ℤ) : ℝ :=
  if (q.pair (i,j)).1 = (q.pair (i,j)).2 then 0 else 1

theorem CrossingRow.Schedule.occupied_bound (q : r.Schedule) (i j : ℤ) :
    |q.occupied i j| ≤ 1 := by
  unfold occupied
  split <;> norm_num

theorem CrossingRow.startSum_eq (r : CrossingRow) (V : ℤ → F) (N : ι → ℕ)
    (Y : ι → ℤ × ℤ → Z) (k : ι) (G : RankTest (Marks F) Z) :
    r.startSum V N Y (largeSquare ∘ N) k G =
      markedSum N (fun n i j => Y n (i,j)) (fun i j => (r.point V i,r.point V j))
        (fun _ _ => 1) k (unpackTest G) := by
  simp only [startSum,Function.comp_apply,markedSum,squareMean,largeSquare,one_mul]
  rfl

theorem CrossingRow.Schedule.cellSum_eq (q : r.Schedule) (V : ℤ → F) (N : ι → ℕ)
    (S : ι → ℤ → Z) (k : ι) (G : RankTest (Marks F) Z) :
    q.cellSum V N S k G =
      markedSum N (fun n _ j => S n j) (q.cellMarks V) q.occupied k (unpackTest G) := by
  unfold cellSum markedSum squareMean largeSquare
  apply congrArg (fun x : ℝ => x/(N k:ℝ)^2)
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [cellValue,occupied,cellMarks,unpackTest,gridMark]
  split <;> simp

variable [MeasurableSpace F]

def cellIntensity (μ : Measure (ℝ × F)) : Measure (Marks F) :=
  swapIntensity (μ.prod μ) (fun p => p.1.1) (fun p => p.2.1)

theorem cellIntensity_finite {μ : Measure (ℝ × F)} [IsFiniteMeasure μ]
    (hspeed : ∀ᵐ p ∂μ, |p.1| ≤ 1) : IsFiniteMeasure (cellIntensity μ) := by
  apply swapIntensity_finite (C := 1+1)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hspeed,
    Measure.quasiMeasurePreserving_snd.ae hspeed] with p hp hq
  exact (abs_sub _ _).trans (add_le_add hq hp)

variable [MetricSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {μ : Measure (ℝ × F)} [IsFiniteMeasure μ] {V : ℤ → F}
    {l : Filter ι} {N : ι → ℕ} {c : ℕ → ℝ × F}
    {L : ℝ → Measure Z} {M : ℝ → ℝ → Measure Z}

theorem CrossingRow.Schedule.rankLimits_of_hats (q : r.Schedule)
    (hc : DenseRange c) (ht : Tendsto N l atTop) (hspeed : ∀ᵐ p ∂μ, |p.1| ≤ 1)
    (hL : EvalMeasurable L) (hl : ∀ t, L t univ ≤ 1)
    (hM : EvalMeasurable (Function.uncurry M)) (hm : ∀ r s, M r s univ ≤ 1)
    {Y : ι → ℤ × ℤ → Z} {S : ι → ℤ → Z}
    (hy : GridLimit l N (fun n i j => Y n (i,j)) (Function.uncurry M))
    (hs : GridLimit l N (fun n _ j => S n j) (fun p => L p.2))
    (hY : ∀ R, HatCancellation c (μ.prod μ) l N R
      (gridMark N (fun n i j => Y n (i,j)))
      (fun i j => (r.point V i,r.point V j)) (fun _ _ => 1))
    (hS : ∀ R, HatCancellation c (cellIntensity μ) l N R
      (gridMark N (fun n _ j => S n j)) (q.cellMarks V) q.occupied) :
    RankLimits l (μ.prod μ) (fun p => p.1.1) (fun p => p.2.1) L M
      (r.startSum V N Y (largeSquare ∘ N)) (q.cellSum V N S) := by
  constructor
  · intro G hg hk
    have he := hy.marked hc ht (fun _ _ => by norm_num) hY
      (continuous_unpackTest hg) (compact_unpackTest hk) (fun _ => NNReal.coe_nonneg _)
    have hf : Measurable (fun p => (G p : ENNReal)) := (ENNReal.continuous_coe.comp hg).measurable
    simp only [unpackTest,ENNReal.ofReal_coe_nnreal] at he
    rw [rank_grid_integral hM (fun _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hm _ _)) hf] at he
    simp only [CrossingRow.startSum_eq]
    exact he
  intro G hg hk
  have hfin : IsFiniteMeasure (cellIntensity μ) := cellIntensity_finite hspeed
  have he := hs.marked hc ht q.occupied_bound hS
    (continuous_unpackTest hg) (compact_unpackTest hk) (fun _ => NNReal.coe_nonneg _)
  have hf : Measurable (fun p => (G p : ENNReal)) := (ENNReal.continuous_coe.comp hg).measurable
  simp only [unpackTest,ENNReal.ofReal_coe_nnreal] at he
  unfold cellIntensity at he hfin
  rw [swap_grid_integral measurable_fst.fst measurable_snd.fst (hL.comp measurable_snd)
    (fun _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hl _)) hf] at he
  simp only [CrossingRow.Schedule.cellSum_eq]
  exact he

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ι → ℝ}
    {η : E → Z} {Y S : ℤ → E}

def differenceSample (η : E → Z) (D : ι → ℝ) (Y : ℤ → E)
    (n : ι) (p : ℤ × ℤ) : Z := η ((D n)⁻¹ • (Y p.2-Y p.1))

def clockSample (η : E → Z) (D : ι → ℝ) (S : ℤ → E) (n : ι) (j : ℤ) : Z :=
  η ((D n)⁻¹ • S j)

theorem CrossingRow.Schedule.rankLimits (q : r.Schedule)
    (hc : DenseRange c) (ht : Tendsto N l atTop) (hspeed : ∀ᵐ p ∂μ, |p.1| ≤ 1)
    (hL : EvalMeasurable L) (hl : ∀ t, L t univ ≤ 1)
    (hM : EvalMeasurable (Function.uncurry M)) (hm : ∀ r s, M r s univ ≤ 1)
    (hy : GridLimit l N (fun n i j => differenceSample η D Y n (i,j)) (Function.uncurry M))
    (hs : GridLimit l N (fun n _ j => clockSample η D S n j) (fun p => L p.2))
    (hd : Tendsto D l atTop) (hη : UniformContinuous η)
    (hY : ∀ R, MeanTight l N R (stepSize Y)) (hS : ∀ R, MeanTight l N R (stepSize S))
    (hrow : CenteredMarks c μ l N (r.point V))
    (hcell : CenteredCells c (cellIntensity μ) l N (q.cellMarks V) q.occupied) :
    RankLimits l (μ.prod μ) (fun p => p.1.1) (fun p => p.2.1) L M
      (r.startSum V N (differenceSample η D Y) (largeSquare ∘ N))
      (q.cellSum V N (clockSample η D S)) :=
  q.rankLimits_of_hats hc ht hspeed hL hl hM hm hy hs
    (hrow.hats ht hd hη hY) (hcell.hats ht hd hη hS q.occupied_bound)

end Directions.BandGap.Lift
