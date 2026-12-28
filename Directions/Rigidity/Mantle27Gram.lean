module

public import Directions.Rigidity.Mantle27Sphere

/-!
# Tensor powers of the chord kernel as sums of squares
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {u : X → ℂ} {d : X → ℝ}

def chordPow (u : X → ℂ) (n : ℕ) (x y : X) := chord (u x) (u y) ^ n

def featureMul (u : X → ℂ) (d : X → ℝ) (j : Fin 6) (x : X) :=
  feature j (u x) * d x

omit [IsFiniteMeasure μ] in
theorem Box.feature (hd : Box μ d) (hu : Measurable u) (j : Fin 6) :
    Box μ (featureMul u d j) := by
  refine ⟨((continuous_feature j).measurable.comp hu).mul hd.measurable,?_⟩
  filter_upwards [hd.bound] with x hx
  rw [featureMul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (feature_bound _ _)).trans hx

theorem chordPow_integrable (hu : Measurable u) (n : ℕ) :
    Integrable (Function.uncurry (chordPow u n)) (μ.prod μ) := by
  have hm := continuous_chord.measurable.comp
    ((hu.comp (measurable_fst (β := X))).prodMk (hu.comp measurable_snd))
  apply Integrable.of_bound (hm.pow_const n).aestronglyMeasurable 1
  refine ae_of_all _ fun p => ?_
  change ‖chord (u p.1) (u p.2) ^ n‖ ≤ 1
  rw [norm_pow,Real.norm_eq_abs,abs_of_nonneg (chord_nonneg _ _)]
  exact pow_le_one₀ (chord_nonneg _ _) (chord_le _ _)

theorem chordPow_zero (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℂ) (d : X → ℝ) :
    interact μ (chordPow u 0) d d = (∫ x, d x ∂μ)^2 := by
  simp only [interact,pair,chordPow,pow_zero,one_mul,sq]
  simp_rw [mul_comm (d (Prod.snd _)) (d (Prod.fst _))]
  exact integral_prod_mul d d

theorem chordPow_next (hu : Measurable u) (hd : Box μ d) (n : ℕ) :
    interact μ (chordPow u (n+1)) d d =
      ∑ j, interact μ (chordPow u n) (featureMul u d j) (featureMul u d j) := by
  have hi (j : Fin 6) (_ : j ∈ (Finset.univ : Finset (Fin 6))) :=
    integrable_pair (chordPow_integrable hu n) (hd.feature hu j) (hd.feature hu j)
  unfold interact
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [pair,chordPow,featureMul,pow_succ]
  rw [chord_gram (u p.1) (u p.2)]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem chordPow_nonneg (hu : Measurable u) (hd : Box μ d) (n : ℕ) :
    0 ≤ interact μ (chordPow u n) d d := by
  induction n generalizing d with
  | zero => rw [chordPow_zero]; exact sq_nonneg _
  | succ n ih =>
    rw [chordPow_next hu hd]
    exact Finset.sum_nonneg fun j _ => ih (hd.feature hu j)

end Directions.Mantle
