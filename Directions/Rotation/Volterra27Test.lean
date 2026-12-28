module

public import Directions.Rotation.Volterra27Whole

/-!
# A scalar tail test with a prescribed weighted median
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

/-- Lower bound for the cost after optimizing the split between sides.
The shorter unselected tail has length x. -/
def cost (q : ℝ → ℝ) (m t x : ℝ) :=
  (1+m)*(total q m-total q x) - 2*(moment q m-moment q x)
    + 2*t*total q x - (m-x-t)*(1-total q m)

/-- The necessary inequality for a cut, with no prescribed split. -/
def TailBound (q : ℝ → ℝ) (m t : ℝ) : Prop :=
  ∃ x ∈ Icc (0:ℝ) m, cost q m t x ≤ t + m/2*total q m - moment q m

variable {q : ℝ → ℝ} {m s t x : ℝ}

theorem Window.supporting (w : Window q) (hm : m ≤ 13/25) (hs : s ≤ m) (hx : x ≤ m) :
    total q x - total q s ≤ (x-s) * q (1-s) ∧
    s*(total q x - total q s) ≤ moment q x - moment q s := by
  rcases le_total s x with h | h
  · exact ⟨(total_bounds w.mono h).2, (w.moment_bounds (hx.trans hm) h).1⟩
  exact ⟨by linarith only [(total_bounds w.mono h).1],
    by linarith only [(w.moment_bounds (hs.trans hm) h).2]⟩

theorem Window.cost_min (w : Window q) (hm : m ≤ 13/25) (hs : s ≤ m) (hx : x ≤ m)
    (hp : 0 ≤ 1+m-2*s-2*t)
    (he : (1+m-2*s-2*t) * q (1-s) = 1-total q m) :
    cost q m t s ≤ cost q m t x := by
  obtain ⟨h₁,h₂⟩ := w.supporting hm hs hx
  unfold cost
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hp,
    congrArg (fun u => (x-s)*u) he]

theorem Window.median_geometry (w : Window q) (hm : m ∈ Icc (0:ℝ) (13/25))
    (hs : s ∈ Icc (0:ℝ) m) (he : total q s = total q m/2) :
    2*s ≤ m ∧ 0 ≤ moment q m - 2*moment q s ∧
    total q m / 2 ≤ (m-s) * q (1-s) := by
  have h := (total_bounds w.mono hs.1).1
  rw [sub_zero,total_zero,sub_zero] at h
  have h' := (total_bounds w.mono hs.2).2
  have h₁ := (w.moment_bounds hm.2 hs.2).1
  have h₂ := (w.moment_bounds (hs.2.trans hm.2) hs.1).2
  rw [moment_zero,total_zero,sub_zero,sub_zero] at h₂
  refine ⟨?_, ?_, by linarith only [h', he]⟩
  · exact le_of_mul_le_mul_right (by linarith only [h,h',he]) (w.positive (hs.2.trans hm.2))
  · linarith only [h₁,h₂,congrArg (fun v => s*v) he]

theorem Window.median_test (w : Window q) (hm : m ∈ Icc (0:ℝ) (13/25))
    (hs : s ∈ Icc (0:ℝ) m) (he : total q s = total q m/2)
    (htest : ∀ t ∈ Ioo (0:ℝ) m, TailBound q m t) :
    total q m / 2 ≤ (1-total q m)*(m-s) + (moment q m - 2*moment q s) := by
  obtain ⟨hsm, hmoment, hmz⟩ := w.median_geometry hm hs he
  have hz := w.positive (hs.2.trans hm.2)
  have hq : q (1-s) ≤ 1 := (w.mono (by linarith only [hs.1])).trans w.cap
  have hu := (w.growth hm).2
  let t := (1 + m - 2*s - (1-total q m)/q (1-s))/2
  have heq : (1+m-2*s-2*t) * q (1-s) = 1-total q m := by
    dsimp [t]
    field_simp
    ring
  rcases le_or_gt t 0 with ht | ht
  · have hlow : q (1-s) ≤ 1-total q m := by
      linarith only [heq, mul_le_mul_of_nonneg_right
        (show 1 ≤ 1+m-2*s-2*t by linarith only [ht,hsm]) hz.le]
    linarith only [hmoment, hmz, mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hs.2)]
  have hpos : 0 < 1+m-2*s-2*t :=
    pos_of_mul_pos_left (heq.symm ▸ (show 0 < 1-total q m by linarith only [hu,hm.2])) hz.le
  have hts : t ≤ m-s := by
    linarith only [hu,heq,mul_le_of_le_one_right hpos.le hq]
  have hsp : 0 < s := by
    by_contra! h
    rw [h.antisymm hs.1, total_zero] at he
    linarith only [(w.growth hm).1,he,ht,hts,hs.1]
  obtain ⟨x,hx,hc⟩ := htest t ⟨ht,by linarith only [hts,hsp]⟩
  have hc' := (w.cost_min hm.2 hs.2 hx.2 hpos.le heq).trans hc
  unfold cost at hc'
  rw [he] at hc'
  linarith only [hc']

theorem Window.medians (w : Window q)
    (h : ∀ m ∈ Icc (0:ℝ) (13/25), ∀ t ∈ Ioo (0:ℝ) m, TailBound q m t) :
    Medians q :=
  fun _ hm _ hs he => w.median_test hm hs he (h _ hm)

end Directions.Volterra
