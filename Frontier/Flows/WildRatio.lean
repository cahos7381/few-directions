/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildLinks

/-!
# A third abscissa read from two different contact hours
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v τ : ℤ → ℝ} {i j k l e : ℤ} {X U t : Clock}

def rel (X : Clock) (i k l : ℤ) (n : ℕ) := (X n l-X n i)/(X n k-X n i)

def Known (X : Clock) (i k l : ℤ) := ∃ r, Tendsto (rel X i k l) atTop (𝓝 r)

theorem RankedX.apart (hx : RankedX v X) (hi : v i ≠ v k) :
    ∀ᶠ n in atTop, X n i-X n k ≠ 0 := by
  rcases lt_or_gt_of_ne hi with h|h
  · exact (hx h).mono fun _ he => sub_ne_zero.mpr he.ne'
  exact (hx h).mono fun _ he => sub_ne_zero.mpr he.ne

theorem Known.extend (h : Known X i k j) (h' : Known X i j l)
    (ha : ∀ᶠ n in atTop, X n j-X n i ≠ 0) : Known X i k l := by
  obtain ⟨_,hr⟩ := h
  obtain ⟨_,hs⟩ := h'
  refine ⟨_,(hs.mul hr).congr' ?_⟩
  filter_upwards [ha] with n he
  simp only [rel]
  exact div_mul_div_cancel₀ he

theorem Known.change (h : Known X i k j) (ha : ∀ᶠ n in atTop, X n k-X n i ≠ 0) :
    Known X k i j := by
  obtain ⟨_,hr⟩ := h
  refine ⟨_,(hr.const_sub 1).congr' ?_⟩
  filter_upwards [ha] with n he
  simp only [rel]
  rw [one_sub_div he,sub_sub_sub_cancel_right,← neg_sub (X n i) (X n k),div_neg,
    ← neg_div,neg_sub]

theorem gap_limit (hc : Calibrates t e τ) (a b : ℤ) :
    Tendsto (lag t e a b) atTop (𝓝 (τ b-τ a)) := by
  apply ((hc b).sub (hc a)).congr'
  filter_upwards with n
  simp only [lag,← sub_div,sub_sub_sub_cancel_right]

theorem Link.ratio (h : Link d v τ i k j) (hik : v i ≠ v k)
    (he : Realizes d v t X U) (hx : RankedX v X) (hc : Calibrates t e τ) :
    Tendsto (rel X i k j) atTop (𝓝 ((τ (d.hit k i)-τ (d.hit j k)) /
      (τ (d.hit j i)-τ (d.hit j k)))) := by
  have hn := sub_ne_zero.mpr h.2.2
  have hd := gap_limit hc (d.hit j k) (d.hit j i)
  apply ((gap_limit hc (d.hit j k) (d.hit k i)).div hd hn).congr'
  filter_upwards [he.triangle h.2.1 hik.symm h.1,hd.eventually_ne hn,hx.apart hik.symm]
    with n heq hne hap
  apply (div_eq_div_iff hne hap).mpr
  unfold lag
  rw [div_mul_eq_mul_div,← mul_div_assoc,mul_comm (_ - t n _),heq]

theorem Link.known (h : Link d v τ i k j) (hik : v i ≠ v k)
    (he : Realizes d v t X U) (hx : RankedX v X) (hc : Calibrates t e τ) :
    Known X i k j := ⟨_,h.ratio hik he hx hc⟩

end Directions.BandGap.Lift.Rank.Wild
