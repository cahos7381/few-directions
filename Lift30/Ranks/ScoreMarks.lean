module

public import Lift30.Flows.SquarePaths
public import Lift30.Local.LocalScoreLaw

/-! # Compact marks for the transported tangent and the varying clock -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths
namespace Lift30.Second

abbrev Bounded (M : ℝ) := Set.Icc (-|M|) |M|
abbrev Extra (M : ℝ) := Bounded M × Bounded 1 × Bounded 1

def clip (M z : ℝ) : Bounded M :=
  Set.projIcc _ _ (neg_le_self (abs_nonneg M)) z

theorem clip_eq {M z : ℝ} (hz : |z| ≤ M) : (clip M z : ℝ) = z := by
  rw [clip, Set.projIcc_of_mem _ (abs_le.mp (hz.trans (le_abs_self _)))]

def weight (c : ℝ) := 1/(1+|c|)

theorem weight_pos (c : ℝ) : 0 < weight c := by unfold weight; positivity

theorem weight_bound (c : ℝ) : |weight c| ≤ 1 := by
  rw [abs_of_pos (weight_pos c),weight]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (abs_nonneg _))

theorem tilt_bound (c : ℝ) : |weight c*c| ≤ 1 := by
  rw [abs_mul,abs_of_pos (weight_pos c),weight,one_div,inv_mul_le_iff₀ (by positivity)]
  linarith

theorem weight_norm (c : ℝ) : weight c + |weight c*c| = 1 := by
  rw [abs_mul,abs_of_pos (weight_pos c),← mul_one_add,weight,div_mul_cancel₀ _ (by positivity)]

theorem weight_mono {c B : ℝ} (h : |c| ≤ B) : weight B ≤ weight c := by
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_right (h.trans (le_abs_self _)) _)

def mark (M z d c : ℝ) : Extra M :=
  (clip M z,clip 1 (d*weight c),clip 1 (d*(weight c*c)))

theorem mark_z {M z : ℝ} (hz : |z| ≤ M) (d c : ℝ) :
    ((mark M z d c).1:ℝ) = z := clip_eq hz

theorem mark_r {d : ℝ} (hd : d = 0 ∨ d = 1) (M z c : ℝ) :
    ((mark M z d c).2.1:ℝ) = d*weight c := by
  apply clip_eq
  rcases hd with h|h
  · simp [h]
  · simpa [h] using weight_bound c

theorem mark_s {d : ℝ} (hd : d = 0 ∨ d = 1) (M z c : ℝ) :
    ((mark M z d c).2.2:ℝ) = d*(weight c*c) := by
  apply clip_eq
  rcases hd with h|h
  · simp [h]
  · simpa [h] using tilt_bound c

theorem mark_norm {d : ℝ} (hd : d = 0 ∨ d = 1) (M z c : ℝ) :
    ((mark M z d c).2.1:ℝ) + |((mark M z d c).2.2:ℝ)| = d := by
  rw [mark_r hd,mark_s hd]
  rcases hd with h|h
  · simp [h]
  · simpa [h] using weight_norm c

def signal (B v z r s : ℝ) := v*(r*z-s*v)/max r (weight B)

theorem signal_eq {B c : ℝ} (hc : |c| ≤ B) (v z : ℝ) :
    signal B v z (weight c) (weight c*c) = v*(z-c*v) := by
  rw [signal,max_eq_left (weight_mono hc)]
  apply (div_eq_iff (weight_pos c).ne').mpr
  ring

theorem signal_zero (B v z : ℝ) : signal B v z 0 0 = 0 := by simp [signal]

theorem signal_factored (B v z r s : ℝ) (hr : r ≠ 0) :
    signal B v z r s = r/max r (weight B)*v*(z-(s/r)*v) := by
  have hm : 0 < max r (weight B) := (weight_pos B).trans_le (le_max_right _ _)
  unfold signal
  field_simp

abbrev Layer (K : Type*) (M : ℝ) := World (K × Extra M)

variable {K : Type*} {M : ℝ}

def z (x : Layer K M) (t a : ℤ) : ℝ := (x.2 (t,a)).2.1
def r (x : Layer K M) (t a : ℤ) : ℝ := (x.2 (t,a)).2.2.1
def s (x : Layer K M) (t a : ℤ) : ℝ := (x.2 (t,a)).2.2.2
def lifted (x : Layer K M) (i : ℤ) : ℝ := z x 0 i
def clock (x : Layer K M) (t : ℤ) : ℝ := s x t 0 / r x t 0

theorem z_bound (x : Layer K M) (t a : ℤ) : |z x t a| ≤ |M| :=
  abs_le.mpr (x.2 (t,a)).2.1.property

variable [TopologicalSpace K]

theorem continuous_z (t a : ℤ) : Continuous (fun x : Layer K M => z x t a) :=
  continuous_subtypeVal.comp (continuous_mark (t,a)).snd.fst

theorem continuous_r (t a : ℤ) : Continuous (fun x : Layer K M => r x t a) :=
  continuous_subtypeVal.comp (continuous_mark (t,a)).snd.snd.fst

theorem continuous_s (t a : ℤ) : Continuous (fun x : Layer K M => s x t a) :=
  continuous_subtypeVal.comp (continuous_mark (t,a)).snd.snd.snd

theorem continuous_lifted (i : ℤ) : Continuous (fun x : Layer K M => lifted x i) :=
  continuous_z 0 i

end Lift30.Second
