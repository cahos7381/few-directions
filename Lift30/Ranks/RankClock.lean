/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankRatios

/-!
# The physical clock and intercepts obtained from a maximal gap
-/

@[expose] public section
noncomputable section
open Filter Function
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

def Calibrates (t : Clock) (h : ℤ) (τ : ℤ → ℝ) : Prop :=
  ∀ j, Tendsto (lag t h 0 j) atTop (𝓝 (τ j))

def Intercepts (d : Diagram) (x u τ : ℤ → ℝ) : Prop :=
  ∀ i k, u i-u k = (x i-x k)*τ (d.hit i k)

def ordinate (t X U : Clock) (h : ℤ) (n : ℕ) (i : ℤ) : ℝ :=
  (U n i-U n 0-(X n i-X n 0)*t n 0)/(t n (h+1)-t n h)

def reference (d : Diagram) (x τ : ℤ → ℝ) (i : ℤ) : ℝ :=
  (x i-x 0)*τ (d.hit i 0)

variable {s : Scale} {t X U : Clock} {h : ℤ} {τ x u : ℤ → ℝ} {d : Diagram}

theorem Reads.calibrate (hr : Reads s t) (hh : ∀ e, s.le e h) :
    ∃ τ, Calibrates t h τ := by
  have hf (j : ℤ) : FiniteLag t h 0 j := hr.finite_of_linked
    ⟨fun k _ _ => hh k,fun k _ _ => hh k⟩
  exact Classical.axiomOfChoice fun j => hf j

theorem Calibrates.zero (hc : Calibrates t h τ) : τ 0 = 0 := by
  apply tendsto_nhds_unique (hc 0)
  unfold lag
  simp

theorem Calibrates.mono (hc : Calibrates t h τ) (hr : Reads s t) :
    Monotone τ := by
  intro i j hij
  apply le_of_tendsto_of_tendsto (hc i) (hc j)
  filter_upwards [hr.weak hij,hr.strict (show h < h+1 by omega)] with n hn ht
  exact div_le_div_of_nonneg_right (sub_le_sub hn le_rfl) (sub_nonneg.mpr ht.le)

theorem Calibrates.unit (hc : Calibrates t h τ) (hr : Reads s t) :
    τ (h+1) - τ h = 1 := by
  apply tendsto_nhds_unique ((hc (h+1)).sub (hc h))
  apply tendsto_const_nhds.congr'
  filter_upwards [hr.strict (show h < h+1 by omega)] with n hn
  unfold lag
  rw [← sub_div,sub_sub_sub_cancel_right,div_self (sub_ne_zero.mpr hn.ne')]

theorem Realizes.ordinate (he : Realizes d t X U) (i k : ℤ) (h : ℤ) :
    ∀ᶠ n in atTop, Rank.ordinate t X U h n i - Rank.ordinate t X U h n k =
      (X n i-X n k)*lag t h 0 (d.hit i k) n := by
  by_cases hik : i = k
  · subst k
    simp
  filter_upwards [he i k hik] with n hn
  unfold Rank.ordinate lag
  rw [← sub_div,← mul_div_assoc]
  congr 1
  linear_combination hn

theorem Realizes.reference_limit (he : Realizes d t X U)
    (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i))) (hc : Calibrates t h τ)
    (i : ℤ) : Tendsto (fun n => Rank.ordinate t X U h n i) atTop (𝓝 (reference d x τ i)) := by
  apply (((hx i).sub (hx 0)).mul (hc (d.hit i 0))).congr'
  filter_upwards [he.ordinate i 0 h] with n hn
  simpa only [Rank.ordinate,sub_self,zero_mul,zero_sub,zero_div,sub_zero] using hn.symm

theorem Realizes.intercepts (he : Realizes d t X U)
    (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i))) (hc : Calibrates t h τ) :
    Intercepts d x (reference d x τ) τ := by
  intro i k
  have hl := he.reference_limit hx hc
  exact tendsto_nhds_unique ((hl i).sub (hl k))
    ((((hx i).sub (hx k)).mul (hc (d.hit i k))).congr'
      ((he.ordinate i k h).mono (fun _ hw => hw.symm)))

end Directions.BandGap.Lift.Rank
