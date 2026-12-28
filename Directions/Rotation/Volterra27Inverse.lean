module

public import Directions.Rotation.Volterra27Moment

/-!
# From a weighted median inequality to a uniform moment bound
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

/-- All right-hand tails pass the weighted median test. -/
def Medians (q : ℝ → ℝ) : Prop :=
  ∀ m ∈ Icc (0:ℝ) (13/25), ∀ s ∈ Icc (0:ℝ) m, total q s = total q m / 2 →
    total q m / 2 ≤ (1-total q m)*(m-s) + (moment q m - 2*moment q s)

variable {q : ℝ → ℝ} {m s a b : ℝ}

/-- No differentiability of the quantile is used in the change of variables.
The inverse exists on the image, and the values elsewhere are arbitrary. -/
theorem Window.inverse (w : Window q) :
    ∃ x : ℝ → ℝ, ∀ a ∈ Icc 0 (total q (13/25)),
      x a ∈ Icc (0:ℝ) (13/25) ∧ total q (x a) = a := by
  have h (a : ℝ) : ∃ m : ℝ, a ∈ Icc 0 (total q (13/25)) →
      m ∈ Icc (0:ℝ) (13/25) ∧ total q m = a := by
    by_cases ha : a ∈ Icc 0 (total q (13/25))
    · have h₀ : a ∈ Icc (total q 0) (total q (13/25)) := by rwa [total_zero]
      obtain ⟨m, hm, he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 13/25)
        (total_continuous w.mono).continuousOn h₀
      exact ⟨m, fun _ => ⟨hm, he⟩⟩
    exact ⟨0, fun h' => (ha h').elim⟩
  exact ⟨fun a => (h a).choose, fun a => (h a).choose_spec⟩

theorem Window.secant (w : Window q) (hm : m ∈ Icc (0:ℝ) (13/25))
    (hs : s ∈ Icc (0:ℝ) (13/25)) (h : total q s ≤ total q m) :
    (total q m-total q s)*(m-5*(total q m-total q s)) ≤ moment q m - moment q s ∧
    moment q m - moment q s ≤ (total q m-total q s)*m := by
  have hsm := (w.strict.le_iff_le hs hm).mp h
  obtain ⟨hl, hu⟩ := w.moment_bounds hm.2 hsm
  have hs' : m-5*(total q m-total q s) ≤ s := by linarith only [w.increment hm.2 hsm]
  rw [mul_comm s] at hl
  rw [mul_comm m] at hu
  exact ⟨(mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr h)).trans hl, hu⟩

theorem Window.poly_moment (w : Window q) (h : Medians q) :
    poly (total q (13/25)) ≤ moment q (13/25) := by
  let A := total q (13/25)
  have hL : (13/25:ℝ) ∈ Icc (0:ℝ) (13/25) := ⟨by norm_num, le_rfl⟩
  have hA : A ∈ Icc 0 A := ⟨by linarith only [(w.growth hL).1],le_rfl⟩
  have h₀ : (0:ℝ) ∈ Icc 0 A := ⟨le_rfl,hA.1⟩
  obtain ⟨x,hx⟩ := w.inverse
  have hx₀ : x 0 = 0 := w.strict.injOn (hx 0 h₀).1 ⟨le_rfl,hL.1⟩
    ((hx _ h₀).2.trans (total_zero q).symm)
  have hxL : x A = 13/25 := w.strict.injOn (hx A hA).1 hL (hx _ hA).2
  let X (a : ℝ) := moment q (x a)
  have h' : poly A ≤ X A := by
    refine moment_barrier (x := x) (X := X) ((w.growth hL).2.trans (by norm_num))
      (by rw [show X 0 = moment q (x 0) by rfl, hx₀, moment_zero])
      (fun _ ha => w.moment_pos (hx _ ha).1) ?_ ?_ hA
    · intro a ha b hb
      have hb' : b ∈ Icc 0 A := ⟨hb.1, hb.2.trans ha.2⟩
      have hu := w.secant (hx a ha).1 (hx b hb').1 (by rw [(hx _ hb').2, (hx _ ha).2]; exact hb.2)
      rw [(hx _ hb').2, (hx _ ha).2] at hu
      exact hu
    · intro a ha
      have hh : a/2 ∈ Icc 0 A :=
        ⟨div_nonneg ha.1 (by norm_num), (half_le_self ha.1).trans ha.2⟩
      have hs : x (a/2) ≤ x a :=
        (w.strict.le_iff_le (hx _ hh).1 (hx _ ha).1).mp
          (by rw [(hx _ hh).2, (hx _ ha).2]; exact half_le_self ha.1)
      have hh' := h _ (hx _ ha).1 _ ⟨(hx _ hh).1.1, hs⟩ (by rw [(hx _ hh).2, (hx _ ha).2])
      rw [(hx _ ha).2] at hh'
      exact hh'
  rwa [show X A = moment q (x A) by rfl, hxL] at h'

theorem Window.weight_bound (w : Window q) (h : Medians q) :
    (∫ u in (12/25:ℝ)..1, (u-12/25)*q u) ≤ 12021/100000 := by
  have hL : (13/25:ℝ) ∈ Icc (0:ℝ) (13/25) := ⟨by norm_num, le_rfl⟩
  have ht := poly_cap (show 0 ≤ total q (13/25) by linarith only [(w.growth hL).1])
  have he : (∫ u in (12/25:ℝ)..1, (u-12/25)*q u) =
      (13/25)*total q (13/25) - moment q (13/25) := by
    unfold total moment
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (w.mono.intervalIntegrable.const_mul _) (moment_integrable w.mono _ _),
      show (1-13/25:ℝ) = 12/25 by norm_num]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  linarith only [he, ht, w.poly_moment h]

end Directions.Volterra
