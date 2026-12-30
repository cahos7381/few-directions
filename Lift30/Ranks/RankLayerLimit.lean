/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankLayerTriple

/-!
# Calibration at a maximal gap is unchanged by resolving repeated labels
-/

@[expose] public section
noncomputable section
open Filter Function
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {θ : Ratios} {t s X U : Clock} {ε : ℕ → ℝ} {e a b : ℤ}
  {x : ℤ → ℝ} {d : Diagram}

theorem Thickens.vanish (h : Thickens t s ε) (hs : Observes θ s) (hp : Peak θ e)
    (hε : ∀ᶠ n in atTop, 0 ≤ ε n) (hab : a ≤ b)
    (hl : ∀ᶠ n in atTop, t n a < t n b)
    (ht : Tendsto (fun n => ε n / (t n b-t n a)) atTop (𝓝 0)) :
    Tendsto (fun n => ε n / edge s n e) atTop (𝓝 0) := by
  have hm := hs.calibrate hp
  have hu := ht.mul ((hm b).sub (hm a))
  rw [zero_mul] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hε,hs.pos e] with n hn hi
    exact div_nonneg hn hi.le
  filter_upwards [hε,hs.pos e,hl,h b a] with n hn hi hg hf
  change ε n/edge s n e ≤ ε n/(t n b-t n a) *
    ((s n b-s n 0)/edge s n e - (s n a-s n 0)/edge s n e)
  rw [← sub_div,sub_sub_sub_cancel_right]
  have hw : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  calc
    _ = ε n/(t n b-t n a) * ((t n b-t n a)/edge s n e) :=
      (div_mul_div_cancel₀ (sub_pos.mpr hg).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by rw [hf]; exact le_add_of_nonneg_right (mul_nonneg hw hn)) hi.le)
      (div_nonneg hn (sub_nonneg.mpr hg.le))

theorem Layered.transfer (h : Layered θ t) (hp : Peak θ e) :
    (∀ᶠ n in atTop, edge t n e ≠ 0) ∧ Calibrates t e (lengthAt θ e) := by
  obtain ⟨s,ε,hs,hε,hf,a,b,hl,ht⟩ := h.data
  have hab : a ≤ b := by
    by_contra! hh
    obtain ⟨n,hn,hn'⟩ := (hl.and (h.weak hh.le)).exists
    exact hn.not_ge hn'
  have hu : Thickens t s ε := hf
  have hw := hu.vanish hs hp hε hab hl ht
  have he : Tendsto (fun n => edge t n e / edge s n e) atTop (𝓝 1) := by
    have ht' := hw.const_sub 1
    rw [sub_zero] at ht'
    apply ht'.congr'
    filter_upwards [hs.pos e,hu.step e] with n hn he
    rw [one_sub_div hn.ne',he,add_sub_cancel_right]
  refine ⟨?_,?_⟩
  · filter_upwards [he.eventually_ne one_ne_zero] with n hn
    exact fun h => hn (show edge t n e / edge s n e = 0 by rw [h,zero_div])
  intro i
  have hx : Tendsto (fun n => (t n i-t n 0)/edge s n e) atTop (𝓝 (lengthAt θ e i)) := by
    have ht' := (hs.calibrate hp i).sub (hw.const_mul ((i:ℝ)-(0:ℤ)))
    rw [mul_zero,sub_zero] at ht'
    exact ht'.congr' (hu.adjust e 0 i)
  have hy := hx.div he one_ne_zero
  rw [div_one] at hy
  apply hy.congr'
  filter_upwards [hs.pos e] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

theorem Layered.calibrate (h : Layered θ t) (hp : Peak θ e) :
    Calibrates t e (lengthAt θ e) := (h.transfer hp).2

theorem Layered.chart (h : Layered θ t) (hp : Peak θ e) (he : Realizes d t X U)
    (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i))) :
    ChartLimit (Frame.calibrate t X U e) t X U (lengthAt θ e) x
      (reference d x (lengthAt θ e)) where
  valid := (h.transfer hp).1.mono fun _ hn => ⟨one_ne_zero,div_ne_zero one_ne_zero hn⟩
  horizontal i := by simpa only [Frame.calibrate_first] using hx i
  vertical i := by
    simpa only [Frame.calibrate_second] using he.reference_limit hx (h.calibrate hp) i
  time j := by
    simp only [Frame.calibrate_slope]
    exact h.calibrate hp j

end Directions.BandGap.Lift.Rank
