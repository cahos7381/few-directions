/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildPeak

/-!
# Recovering intercepts through any second velocity class
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {a x u τ : ℤ → ℝ} {t X U : Clock} {h : ℤ}

def Matches (d : Matrix) (a x u τ : ℤ → ℝ) : Prop :=
  ∀ ⦃i k⦄, a i ≠ a k → u i - u k = (x i-x k)*τ (d.hit i k)

def Converges (t X U : Clock) (h : ℤ) (u : ℤ → ℝ) : Prop :=
  ∀ i, Tendsto (fun n => Rank.ordinate t X U h n i) atTop (𝓝 (u i))

theorem Realizes.difference (he : Realizes d a t X U)
    (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i))) (hc : Calibrates t h τ)
    {i k : ℤ} (hik : a i ≠ a k) :
    Tendsto (fun n => Rank.ordinate t X U h n i - Rank.ordinate t X U h n k)
      atTop (𝓝 ((x i-x k)*τ (d.hit i k))) := by
  apply (((hx i).sub (hx k)).mul (hc (d.hit i k))).congr'
  filter_upwards [he i k hik] with n hn
  unfold Rank.ordinate lag
  rw [← sub_div,← mul_div_assoc]
  congr 1
  linear_combination -hn

theorem Realizes.limit (he : Realizes d a t X U)
    (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i))) (hc : Calibrates t h τ)
    {k : ℤ} (hk : a 0 ≠ a k) : ∃ u, Converges t X U h u ∧ Matches d a x u τ := by
  have hu (i) : ∃ r, Tendsto (fun n => Rank.ordinate t X U h n i) atTop (𝓝 r) := by
    by_cases hi : a i = a 0
    · have hl := (he.difference hx hc (hi ▸ hk : a i ≠ a k)).sub (he.difference hx hc hk)
      refine ⟨_,hl.congr' ?_⟩
      filter_upwards with n
      simp only [Rank.ordinate,sub_self,zero_mul,sub_zero,zero_div,sub_sub_sub_cancel_right]
    refine ⟨_,(he.difference hx hc hi).congr' ?_⟩
    filter_upwards with n
    simp only [Rank.ordinate,sub_self,zero_mul,sub_zero,zero_div]
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice hu
  exact ⟨u,hu,fun i k hik =>
    tendsto_nhds_unique ((hu i).sub (hu k)) (he.difference hx hc hik)⟩

end Directions.BandGap.Lift.Rank.Wild
