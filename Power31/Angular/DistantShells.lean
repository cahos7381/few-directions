/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SeedGrowth

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- Times chosen before any of the sample or angular scales. -/
def leap : ℕ → ℕ
  | 0 => 128
  | i+1 => 128*(leap i+1)

theorem leap_strict : StrictMono leap := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [leap]
  omega

variable {T : Table} {g : ℕ → ℝ} {a n i j J : ℕ} {K θ β W D : ℝ}

theorem jump_height (hD : 0 < D) (m : ℕ) :
    512*upperShell D m ≤ lowerShell D (128*(m+1)) := by
  have hh : (512:ℝ)*1024 ≤ (9/8:ℝ)^128 := by norm_num
  have hu : (32:ℝ)^m ≤ ((9/8:ℝ)^128)^m :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hh]) _
  rw [lowerShell,upperShell,pow_mul,pow_succ]
  have ht := mul_le_mul hu hh (by norm_num) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right ht hD.le]

theorem lowerShell_mono (hD : 0 < D) : Monotone (lowerShell D) :=
  fun _ _ h => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/8) h) hD.le

theorem jump_start (hD : 0 < D) (i : ℕ) :
    512*(1024*D) ≤ lowerShell D (leap i) := by
  refine le_trans ?_ (lowerShell_mono hD (leap_strict.monotone (Nat.zero_le i)))
  simpa only [upperShell,pow_zero,one_mul,zero_add,mul_one,leap] using jump_height hD 0

theorem jump_sep (hD : 0 < D) (hij : i < j) :
    512*upperShell D (leap i) ≤ lowerShell D (leap j) := by
  refine le_trans ?_ (lowerShell_mono hD (leap_strict.monotone (Nat.succ_le_of_lt hij)))
  rw [leap]
  exact jump_height hD _

theorem no_room (ht : Transfers T a n K θ) (hg : Axis T g)
    (hK : 1 ≤ K) (hp : 0 < θ) (hD : 0 < D)
    (hJ : K < J*β) (hβ : θ*K^(leap J) ≤ β)
    (ha : β ≤ share a n g (-(1024*D)) 0)
    (hb : β ≤ share a n g D (1024*D)) :
    ¬room a n g (16*upperShell D (leap J)) := by
  intro hh
  have hv := upperShell_pos hD (leap J)
  have hc := (le_mul_of_one_le_right hp.le (one_le_pow₀ hK)).trans hβ
  have hw := share_growth ht hg hK hp hD (hc.trans ha) (hβ.trans hb)
    (hh.mono (by linarith only [hv]))
  apply hJ.not_ge
  apply ht.packing (L:=fun i => lowerShell D (leap i)) (U:=fun i => upperShell D (leap i))
    hg (zero_le_one.trans hK) (by positivity) hc ha
  · exact fun i _ => ⟨lowerShell_pos hD _,jump_start hD i⟩
  · intro i hi
    exact hh.mono (mul_le_mul_of_nonneg_left
      (upperShell_mono hD (leap_strict hi).le) (by norm_num))
  · intro i hi
    exact (le_mul_of_one_le_right hp.le (one_le_pow₀ hK)).trans (hw _ (leap_strict hi).le)
  exact fun _ _ hij _ => jump_sep hD hij

def shrink (J : ℕ) : ℝ := 1/(64*32^(leap J)*1024)

theorem shrink_pos (J : ℕ) : 0 < shrink J := by unfold shrink;positivity

theorem Seed.noncollapse (h : Seed T a n β W)
    (ht : Transfers T a n K θ) (hK : 1 ≤ K) (hp : 0 < θ)
    (hJ : K < J*β) (hβ : θ*K^(leap J) ≤ β)
    (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ a+n) :
    shrink J * (T.f j-T.f i) < W := by
  obtain ⟨g,hg,D,hD,hW,ha,hb,k,hk,hk',hh⟩ := h.orient hi hij hj
  have hu : g k ≤ 16*upperShell D (leap J) := le_of_not_gt fun h' =>
    no_room ht hg hK hp hD hJ hβ ha hb ⟨k,hk,hk',h'⟩
  rw [shrink,one_div,inv_mul_eq_div,div_lt_iff₀ (by positivity)]
  have hz := upperShell_pos hD (leap J)
  unfold upperShell at hz hu
  linarith only [hh,hu,hz,mul_le_mul_of_nonneg_left hW
    (by positivity : (0:ℝ) ≤ 32^(leap J))]

end Directions.BandGap.Lift.Polar
