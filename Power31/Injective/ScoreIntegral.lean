/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.CloudFinish
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

open _root_.Lift30
namespace Score

variable {L m t c d : ℝ} {π : ProbabilityMeasure MacroPoint} {p : MacroPoint}

def cut (s : ℝ) := max (1-2*|s|) 0

theorem cut_cont : Continuous cut := by unfold cut; fun_prop
theorem cut_nonneg (s : ℝ) : 0 ≤ cut s := le_max_right _ _
theorem cut_bound (s : ℝ) : cut s ≤ 1 :=
  max_le (sub_le_self _ (by positivity)) zero_le_one
theorem cut_zero {s : ℝ} (h : 1/2 ≤ |s|) : cut s = 0 :=
  max_eq_right (by linarith)
theorem cut_pos {s : ℝ} (h : |s| < 1/2) : 0 < cut s :=
  lt_max_of_lt_left (by linarith)

def trim (v : ℝ) := max (-1) (min 1 v)
theorem trim_cont : Continuous trim := by unfold trim; fun_prop
theorem trim_bound (v : ℝ) : |trim v| ≤ 1 :=
  abs_le.mpr ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
theorem trim_eq {v : ℝ} (hv : |v| ≤ 1) : trim v = v :=
  (congrArg (max (-1)) (min_eq_right (abs_le.mp hv).2)).trans (max_eq_right (abs_le.mp hv).1)

def residue (d z c : ℝ) := d * squash (z-c*d)
theorem residue_bound (d z c : ℝ) : |residue d z c| ≤ |d| := by
  rw [residue,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (squash_bound _).le

def test (L m t c : ℝ) (p : MacroPoint) :=
  cut (L*(p.1-t*trim p.2.1)) * residue (trim p.2.1-m) (p.2.2.2-t*p.2.2.1) c

theorem test_bound (L m t c : ℝ) (p : MacroPoint) : |test L m t c p| ≤ 1+|m| := by
  rw [test,abs_mul,abs_of_nonneg (cut_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cut_bound _)).trans ((residue_bound ..).trans
    ((abs_sub _ _).trans (add_le_add_left (trim_bound _) _)))

theorem test_joint (L m : ℝ) :
    Continuous (fun w : (ℝ × ℝ) × MacroPoint => test L m w.1.1 w.1.2 w.2) := by
  have hc := cut_cont
  have ht := trim_cont
  have hs := squash_continuous
  unfold test residue
  fun_prop

theorem test_cont (L m t c : ℝ) : Continuous (test L m t c) :=
  (test_joint L m).comp ((continuous_const (y:=(t,c))).prodMk continuous_id)

theorem test_int (L m t c : ℝ) (π : ProbabilityMeasure MacroPoint) :
    Integrable (test L m t c) (π:Measure MacroPoint) :=
  (integrable_const (μ:=(π:Measure MacroPoint)) (1+|m|)).mono'
    (test_cont L m t c).aestronglyMeasurable (Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact test_bound ..)

def net (L m : ℝ) (π : ProbabilityMeasure MacroPoint) (t c : ℝ) :=
  ∫ p, test L m t c p ∂(π:Measure MacroPoint)

theorem net_joint (L m : ℝ) :
    Continuous (fun z : ProbabilityMeasure MacroPoint × (ℝ × ℝ) =>
      net L m z.1 z.2.1 z.2.2) := by
  let g := BoundedContinuousFunction.ofNormedAddCommGroup _ (test_joint L m) (1+|m|)
    (fun _ => by rw [Real.norm_eq_abs]; exact test_bound ..)
  let f := fun z : ProbabilityMeasure MacroPoint × (ℝ × ℝ) => (diracProba z.2).prod z.1
  have hf : Continuous f :=
    ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp continuous_snd).prodMk continuous_fst)
  apply ((ProbabilityMeasure.continuous_integral g).comp hf).congr
  intro z
  change (∫ w, g w ∂(Measure.dirac z.2).prod (z.1:Measure MacroPoint)) = _
  rw [integral_prod g (g.integrable _),integral_dirac]
  rfl

theorem net_cont (L m : ℝ) (π : ProbabilityMeasure MacroPoint) :
    Continuous (fun z : ℝ × ℝ => net L m π z.1 z.2) :=
  (net_joint L m).comp ((continuous_const (y:=π)).prodMk continuous_id)

end Score
end Drawing
end Directions.BandGap.Lift.Rank.Wild
