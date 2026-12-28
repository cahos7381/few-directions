module

public import Directions.Reduction.Mantle27Variation

/-!
# Measurable signs at an optimal contact level
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {lo hi u g : Ω → ℝ} {c : ℝ}

/-- The density discrepancy has the correct sign away from the contact level. -/
def Aligned (μ : Measure Ω) (u g : Ω → ℝ) (c : ℝ) : Prop :=
  ∀ᵐ x ∂μ, (0 < g x → c ≤ u x) ∧ (g x < 0 → u x ≤ c)

theorem Threshold.aligned (ht : Threshold μ lo hi u c)
    (hg : ∀ᵐ x ∂μ, -hi x ≤ g x ∧ g x ≤ lo x) : Aligned μ u g c := by
  filter_upwards [ht,hg] with x hx h
  exact ⟨fun hp => hx.1 (hp.trans_le h.2),
    fun hn => hx.2 (neg_lt_zero.mp (h.1.trans_lt hn))⟩

/-- Pass from a signed error measured relative to a cap to its absolutely continuous
part in an ambient reference measure. The singular part need not vanish. -/
theorem Aligned.withDensity (ha : Aligned ν u g c) {w : Ω → ℝ}
    (hw : Measurable w) (hw₀ : 0 ≤ᵐ[μ] w)
    (hac : μ.withDensity (fun x => ENNReal.ofReal (w x)) ≪ ν) :
    Aligned μ u (fun x => g x * w x) c := by
  have h := (ae_withDensity_iff hw.ennreal_ofReal).mp (ha.filter_mono hac.ae_le)
  filter_upwards [hw₀,h] with x hx h'
  change 0 ≤ w x at hx
  rcases hx.eq_or_lt with h0|hp
  · simp [← h0]
  specialize h' (ENNReal.ofReal_pos.mpr hp).ne'
  exact ⟨fun hpos => h'.1 (pos_of_mul_pos_left hpos hx),
    fun hneg => h'.2 (neg_of_mul_neg_left hneg hx)⟩

/-- Break ties according to the error density. -/
def chooser (c v d : ℝ) : ℝ :=
  if c < v then 1 else if v < c then -1 else if 0 < d then 1 else -1

theorem chooser_abs (c v d : ℝ) : |chooser c v d| = 1 := by
  unfold chooser
  split_ifs <;> simp

theorem chooser_measurable (hu : Measurable u) (hg : Measurable g) (c : ℝ) :
    Measurable (fun x => chooser c (u x) (g x)) := by
  unfold chooser
  exact Measurable.ite (measurableSet_lt measurable_const hu) measurable_const
    (Measurable.ite (measurableSet_lt hu measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const hg) measurable_const measurable_const))

theorem chooser_le {v w : ℝ} (hlt : v < w) (c d e : ℝ) :
    chooser c v d ≤ chooser c w e := by
  rcases lt_or_ge v c with h|h
  · rw [show chooser c v d = -1 by simp [chooser,h,h.asymm]]
    exact (abs_le.mp (chooser_abs c w e).le).1
  rw [show chooser c w e = 1 by simp [chooser,h.trans_lt hlt]]
  exact (abs_le.mp (chooser_abs c v d).le).2

theorem chooser_mono (c v w d e : ℝ) :
    0 ≤ (chooser c v d - chooser c w e) * (v-w) := by
  rcases lt_trichotomy v w with h|h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (chooser_le h c d e))
      (sub_nonpos.mpr h.le)
  · rw [h,sub_self,mul_zero]
  exact mul_nonneg (sub_nonneg.mpr (chooser_le h c e d)) (sub_nonneg.mpr h.le)

theorem Aligned.pairing (ha : Aligned μ u g c) :
    (fun x => chooser c (u x) (g x) * g x) =ᵐ[μ] (fun x => |g x|) := by
  filter_upwards [ha] with x hx
  rcases lt_trichotomy (g x) 0 with h|h|h
  · have h₁ := hx.2 h
    simp [chooser,h₁.not_gt,h.not_gt,abs_of_neg h]
  · simp [h]
  have h₁ := hx.1 h
  simp [chooser,h₁.not_gt,h,abs_of_pos h]

end Directions.Mantle
