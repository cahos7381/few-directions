module

public import Lift30.Local.LocalDecouple
/-!
# Applying slow variation to a fixed countable list of mark tests
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι E X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace X] [MeasurableSpace X] [MetricSpace Z]
    {l : Filter ι} {N : ι → ℕ} {D : ι → ℝ}
    {S Y : ℤ → E} {η : E → Z} {c : ℕ → X}
    {μ : Measure X} {ν : Measure (X × X)}

def gridMark (N : ι → ℕ) (z : ι → ℤ → ℤ → Z) (n : ι) (i j : ℤ) : (ℝ × ℝ) × Z :=
  (((i:ℝ)/N n,(j:ℝ)/N n),z n i j)

def CenteredMarks (c : ℕ → X) (μ : Measure X) (l : Filter ι) (N : ι → ℕ)
    (p : ℤ → X) : Prop :=
  ∀ n k R, BlockCentered l N R (fun i =>
    markWeight c n k (p i)-(∫ x, markWeight c n k x ∂μ))

def CenteredCells (c : ℕ → X) (ν : Measure (X × X)) (l : Filter ι) (N : ι → ℕ)
    (m : ℤ → ℤ → X × X) (a : ℤ → ℤ → ℝ) : Prop :=
  ∀ n p, ∃ (H : ℤ → ℝ) (B : ℝ), 0 ≤ B ∧ (∀ j, |H j| ≤ B) ∧
    (∀ R, GridCentered l N R (fun i j => a i j*pairHat c n p (m i j)-H j)) ∧
    ∀ R, BlockCentered l N R (fun j => H j-(∫ x, pairHat c n p x ∂ν))

theorem CenteredMarks.comp {κ : Type*} {l' : Filter κ} {s : κ → ι} {p : ℤ → X}
    (h : CenteredMarks c μ l N p) (hs : Tendsto s l' l) :
    CenteredMarks c μ l' (N ∘ s) p :=
  fun n k R => (h n k R).comp hs

theorem CenteredCells.comp {κ : Type*} {l' : Filter κ} {s : κ → ι}
    {m : ℤ → ℤ → X × X} {a : ℤ → ℤ → ℝ}
    (h : CenteredCells c ν l N m a) (hs : Tendsto s l' l) :
    CenteredCells c ν l' (N ∘ s) m a := by
  intro n p
  obtain ⟨H,B,hB,hb,hg,hc⟩ := h n p
  exact ⟨H,B,hB,hb,fun R => (hg R).comp hs,fun R => (hc R).comp hs⟩

theorem CenteredMarks.hats [SFinite μ] {p : ℤ → X}
    (h : CenteredMarks c μ l N p) (ht : Tendsto N l atTop)
    (hd : Tendsto D l atTop) (hη : UniformContinuous η)
    (hy : ∀ R, MeanTight l N R (stepSize Y)) (R : ℕ) :
    HatCancellation c (μ.prod μ) l N R
      (gridMark N (fun n i j => η ((D n)⁻¹ • (Y j-Y i))))
      (fun i j => (p i,p j)) (fun _ _ => 1) := by
  intro n t ψ hc hk
  have he := (hy R).factor ht hd hη hc hk zero_le_one
    (fun i => markWeight_bound c n t.1 (p i)) zero_lt_one
    (fun j => markWeight_bound c n t.2 (p j)) (h n t.1 R) (h n t.2 R)
  simp only [pairHat,one_mul,integral_prod_mul,← mul_assoc]
  exact he

theorem CenteredCells.hats {m : ℤ → ℤ → X × X} {a : ℤ → ℤ → ℝ}
    (h : CenteredCells c ν l N m a) (ht : Tendsto N l atTop)
    (hd : Tendsto D l atTop) (hη : UniformContinuous η)
    (hs : ∀ R, MeanTight l N R (stepSize S)) (ha : ∀ i j, |a i j| ≤ 1) (R : ℕ) :
    HatCancellation c ν l N R
      (gridMark N (fun n _ j => η ((D n)⁻¹ • S j))) m a := by
  intro n p ψ hc hk
  obtain ⟨H,B,hB,hb,hg,hc'⟩ := h n p
  refine (hs R).column_factor ht hd hη hc hk zero_le_one
    (fun i j => ?_) hB hb (hg R) (hc' R)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha i j)).trans (pairHat_bound _ _ _ _)

end Directions.BandGap.Lift
