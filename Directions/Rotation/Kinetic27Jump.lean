module

public import Directions.Rotation.Kinetic27Motion

/-!
# Local motion robust under perturbations of the starting state
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {M : Motion} {s t u x y z a b δ κ B : ℝ} {f g : ℝ → ℝ}

def Jump (M : Motion) (a b δ s x t y : ℝ) : Prop :=
  y ∈ Icc (0:ℝ) 1 ∧ |M.clock t-M.clock s| < δ ∧
  |y-x| < a*|M.clock t-M.clock s| ∧ M.gap s x t y < b*|M.clock t-M.clock s|

def LocalSteps (M : Motion) (a b s x : ℝ) : Prop :=
  ∀ k : ℝ, |k| = 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∃ y, Jump M a b δ s x (s+k*h) y

def Available (M : Motion) (a b δ κ B s x : ℝ) : Prop :=
  ∃ t y, s+κ ≤ t ∧ t ≤ B ∧ Jump M a b δ s x t y

/-- If a controlled function is locally constant wherever a rank path
has arbitrarily short steps in both directions, it is constant throughout. -/
def Regular (M : Motion) (a b : ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, RankPath M a f → Timed M 1 g →
  ∀ A B : ℝ, A < B →
    (∀ s ∈ Ioo A B, LocalSteps M a b s (f s) → ∀ᶠ t in 𝓝 s, g t = g s) → g B = g A

theorem LocalSteps.reverse (h : LocalSteps M a b s x) : LocalSteps M.reverse a b (-s) x := by
  intro k hk δ hδ
  filter_upwards [h (-k) (by rwa [abs_neg]) δ hδ] with t ht
  obtain ⟨y,hy⟩ := ht
  refine ⟨y,?_⟩
  simp only [Motion.reverse,Jump,neg_neg,neg_sub_neg,show -(-s + k*t) = s + -k*t by ring,
    abs_sub_comm (M.clock s)] 
  exact hy

theorem Regular.reverse (h : Regular M a b) : Regular M.reverse a b := by
  intro f g hf hg A B hab ht
  have hu : (fun x => g (-x)) (-A) = (fun x => g (-x)) (-B) := by
    apply h _ _ hf.reverse hg.reverse (-B) (-A) (neg_lt_neg hab)
    intro s hs hsteps
    have hv := ht (-s) ⟨by linarith only [hs.2],by linarith only [hs.1]⟩ hsteps.reverse
    exact (continuous_neg.tendsto s).eventually hv
  simpa using hu.symm

theorem LocalSteps.exists (h : LocalSteps M a b s x) (hd : 0 < δ) (hs : s < B) :
    ∃ t y, s < t ∧ t < B ∧ Jump M a b δ s x t y := by
  obtain ⟨v,⟨hv,hv'⟩,y,hy⟩ := ((eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds (sub_pos.mpr hs)).filter_mono nhdsWithin_le_nhds)).and
      (h 1 (by simp) δ hd)).exists
  change 0 < v at hv
  exact ⟨s+1*v,y,by linarith only [hv],by linarith only [hv'],hy⟩

/-- Slack in both inequalities can be created by moving the target rank
slightly back towards the initial rank. -/
theorem jump_of_weak (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (ha : 0 < a) (hb : a < b) (hδ : |M.clock t-M.clock s| < δ)
    (hp : 0 < |M.clock t-M.clock s|)
    (h₁ : |y-x| ≤ a*|M.clock t-M.clock s|)
    (h₂ : M.gap s x t y ≤ (a+(b-a)/2)*|M.clock t-M.clock s|) :
    ∃ z, Jump M a b δ s x t z := by
  let r := min 1 ((b-a)/(4*a))
  have hr : 0 < r := lt_min one_pos (div_pos (sub_pos.mpr hb) (by positivity))
  have hr' : r ≤ 1 := min_le_left _ _
  have hc : r*(4*a) ≤ b-a := (le_div_iff₀ (by positivity : 0 < 4*a)).mp (min_le_right _ _)
  let z := (1-r)*y+r*x
  have hz : z ∈ Icc (0:ℝ) 1 := by
    have hr₀ := sub_nonneg.mpr hr'
    exact ⟨add_nonneg (mul_nonneg hr₀ hy.1) (mul_nonneg hr.le hx.1),by
      dsimp [z]; linarith only [mul_le_mul_of_nonneg_left hy.2 hr₀,
        mul_le_mul_of_nonneg_left hx.2 hr.le]⟩
  refine ⟨z,hz,hδ,?_,?_⟩
  · rw [show z-x=(1-r)*(y-x) by unfold z; ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr')]
    exact (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr')).trans_lt
      (mul_lt_of_lt_one_left (mul_pos ha hp) (by linarith))
  have hu := M.same t hy hz
  rw [show z-y=r*(x-y) by unfold z; ring,abs_mul,abs_of_pos hr,abs_sub_comm] at hu
  have ht := mul_pos (sub_pos.mpr hb) hp
  linarith only [M.triangle s x t y t z,hu,h₂,mul_le_mul_of_nonneg_left h₁ hr.le,
    mul_le_mul_of_nonneg_right hc hp.le,ht]

end Directions.Kinetic
