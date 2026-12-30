/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankClock

/-!
# Exact triangular affine readback and its rescaling

At the finite level the same affine map acts on every particle, and
the same induced affine map acts on every slope. All three families
of limits are read at once, even if several limiting times coincide.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

structure Frame where
  r : ℝ
  c : ℝ
  s : ℝ
  p : ℝ
  q : ℝ

namespace Frame

def Valid (f : Frame) : Prop := f.r ≠ 0 ∧ f.c ≠ 0

def first (f : Frame) (x : ℝ) := f.r*x + f.p
def second (f : Frame) (x y : ℝ) := f.c*y + f.s*x + f.q
def slope (f : Frame) (t : ℝ) := (f.c*t + f.s)/f.r

theorem difference (f : Frame) (hf : f.Valid) {x y u w t : ℝ}
    (he : u-w = (x-y)*t) :
    f.second x u - f.second y w = (f.first x - f.first y) * f.slope t := by
  unfold second first slope
  have hr := hf.1
  field_simp
  linear_combination f.r*f.c * he

def rescale (f : Frame) (a b k : ℝ) : Frame :=
  ⟨a*f.r,k*f.c,k*f.s,a*f.p+b,k*f.q⟩

theorem rescale_valid {f : Frame} (hf : f.Valid) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0)
    (b : ℝ) : (f.rescale a b k).Valid := ⟨mul_ne_zero ha hf.1,mul_ne_zero hk hf.2⟩

theorem rescale_first (f : Frame) (a b k x : ℝ) :
    (f.rescale a b k).first x = a*f.first x+b := by simp only [rescale,first]; ring

theorem rescale_second (f : Frame) (a b k x y : ℝ) :
    (f.rescale a b k).second x y = k*f.second x y := by simp only [rescale,second]; ring

theorem rescale_slope (f : Frame) (a b k t : ℝ) :
    (f.rescale a b k).slope t = (k/a)*f.slope t := by
  simp only [rescale,slope]
  rw [div_mul_div_comm,mul_add,← mul_assoc]

def calibrate (t X U : Clock) (h : ℤ) (n : ℕ) : Frame :=
  let g := t n (h+1)-t n h
  ⟨1,1/g,-t n 0/g,0,(X n 0*t n 0 - U n 0)/g⟩

theorem calibrate_first (t X U : Clock) (h : ℤ) (n : ℕ) (i : ℤ) :
    (calibrate t X U h n).first (X n i) = X n i := by simp [first,calibrate]

theorem calibrate_second (t X U : Clock) (h : ℤ) (n : ℕ) (i : ℤ) :
    (calibrate t X U h n).second (X n i) (U n i) = ordinate t X U h n i := by
  simp only [second,calibrate,ordinate]
  ring

theorem calibrate_slope (t X U : Clock) (h : ℤ) (n : ℕ) (j : ℤ) :
    (calibrate t X U h n).slope (t n j) = lag t h 0 j n := by
  simp only [slope,calibrate,lag]
  ring

end Frame

structure ChartLimit (F : ℕ → Frame) (t X U : Clock) (τ x u : ℤ → ℝ) : Prop where
  valid : ∀ᶠ n in atTop, (F n).Valid
  horizontal : ∀ i, Tendsto (fun n => (F n).first (X n i)) atTop (𝓝 (x i))
  vertical : ∀ i, Tendsto (fun n => (F n).second (X n i) (U n i)) atTop (𝓝 (u i))
  time : ∀ j, Tendsto (fun n => (F n).slope (t n j)) atTop (𝓝 (τ j))

variable {F : ℕ → Frame} {s : Scale} {t X U : Clock} {τ x u : ℤ → ℝ}
    {d : Diagram} {h : ℤ}

theorem ChartLimit.crossing (h : ChartLimit F t X U τ x u)
    (he : Realizes d t X U) (i j : ℤ) :
    ∀ᶠ n in atTop, (F n).second (X n i) (U n i) - (F n).second (X n j) (U n j) =
      ((F n).first (X n i) - (F n).first (X n j)) * (F n).slope (t n (d.hit i j)) := by
  by_cases hij : i = j
  · subst j
    simp
  filter_upwards [h.valid,he i j hij] with n hn hw
  exact (F n).difference hn hw

theorem ChartLimit.rescale (h : ChartLimit F t X U τ x u)
    {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) (b : ℝ) :
    ChartLimit (fun n => (F n).rescale a b k) t X U
      (fun j => (k/a)*τ j) (fun i => a*x i+b) (fun i => k*u i) where
  valid := h.valid.mono fun _ hn => Frame.rescale_valid hn ha hk _
  horizontal i := by
    simp only [Frame.rescale_first]
    exact ((h.horizontal i).const_mul a).add_const b
  vertical i := by
    simp only [Frame.rescale_second]
    exact (h.vertical i).const_mul k
  time j := by
    simp only [Frame.rescale_slope]
    exact (h.time j).const_mul (k/a)

theorem Realizes.chart (he : Realizes d t X U) (hr : Reads s t)
    (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i))) (hc : Calibrates t h τ) :
    ChartLimit (Frame.calibrate t X U h) t X U τ x (reference d x τ) where
  valid := by
    filter_upwards [hr.strict (show h < h+1 by omega)] with n hn
    exact ⟨one_ne_zero,div_ne_zero one_ne_zero (sub_ne_zero.mpr hn.ne')⟩
  horizontal i := by simpa only [Frame.calibrate_first] using hx i
  vertical i := by simpa only [Frame.calibrate_second] using he.reference_limit hx hc i
  time j := by
    simp only [Frame.calibrate_slope]
    exact hc j

end Directions.BandGap.Lift.Rank
