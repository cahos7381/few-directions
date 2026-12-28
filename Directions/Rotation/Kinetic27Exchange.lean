module

public import Directions.Rotation.Kinetic27Dichotomy

/-!
# A fast probe forces a bounded slope for the intercept
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} [IsFiniteMeasure ρ] {s t a c δ q R : ℝ} {b : ℝ → ℝ}

theorem real_le_ae {A B : Set Plane} (h : ∀ᵐ p ∂ρ, p ∈ A → p ∈ B) :
    ρ.real A ≤ ρ.real B :=
  ENNReal.toReal_mono (by finiteness) (measure_mono_ae h)

theorem positive_point (hr : HorizontalBound ρ R) {A : Set Plane} (h : 0 < ρ.real A) :
    ∃ p ∈ A, |p.1| ≤ R := by
  by_contra! hu
  have hv : ρ.real A ≤ ρ.real ∅ := by
    apply real_le_ae
    filter_upwards [hr] with p hp
    exact fun h => ((hu p h).not_ge hp).elim
  rw [measureReal_empty] at hv
  exact h.not_ge hv

structure Exchange (ρ : Measure Plane) (s a t c q d : ℝ) : Prop where
  loss : d < ρ.real (below s a \ below t c)
  gain : d < ρ.real (below t c \ below s a)
  left : d < ρ.real (symmDiff (below s a) (below t c) ∩ (Prod.fst ⁻¹' Iic q))
  right : d < ρ.real (symmDiff (below s a) (below t c) ∩ (Prod.fst ⁻¹' Ioi q))

theorem exchange_of_gap
    (h : |level ρ t c - level ρ s a| + 2*δ < |probe ρ t c q - probe ρ s a q|) :
    Exchange ρ s a t c q δ := by
  have hu := h.trans_le (probe_le_turn ρ t c s a q)
  rw [turn_symm,turn_split,level_change] at hu
  have ha := le_abs_self (ρ.real (below t c \ below s a) - ρ.real (below s a \ below t c))
  have hb := neg_le_abs (ρ.real (below t c \ below s a) - ρ.real (below s a \ below t c))
  refine ⟨by linarith only [hu,ha],by linarith only [hu,hb],?_,?_⟩
  · have hx := abs_le.mp (weight_diff ρ s a t c (measurableSet_Iic (a := q)))
    have hy := abs_le.mp (le_refl |level ρ t c-level ρ s a|)
    unfold probe at h
    rcases lt_abs.mp h with h|h <;> linarith only [h,hx.1,hx.2,hy.1,hy.2]
  have hx := abs_le.mp (weight_diff ρ s a t c (measurableSet_Ioi (a := q)))
  have hy := abs_le.mp (le_refl |level ρ t c-level ρ s a|)
  unfold probe at h
  rcases lt_abs.mp h with h|h <;> linarith only [h,hx.1,hx.2,hy.1,hy.2,
    weight_halves ρ s a q,weight_halves ρ t c q]

theorem FastAt.exchange (h : FastAt ρ b s q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[≠] s, Exchange ρ s (b s) t (b t) q (δ*|t-s|) := by
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨δ/2,by positivity,?_⟩
  filter_upwards [h] with t ht
  apply exchange_of_gap
  rwa [show 2*(δ/2*|t-s|)=δ*|t-s| by ring]

theorem Exchange.intercept_bound (h : Exchange ρ s a t c q δ) (hd : 0 ≤ δ)
    (hr : HorizontalBound ρ R) :
    |c-a| ≤ R*|t-s| := by
  obtain ⟨p,hp,hp'⟩ := positive_point hr (hd.trans_lt h.loss)
  obtain ⟨z,hz,hz'⟩ := positive_point hr (hd.trans_lt h.gain)
  have h₁ := (below_iff p).mp hp.1
  have h₂ := lt_of_not_ge (mt (below_iff p).mpr hp.2)
  have h₃ := (below_iff z).mp hz.1
  have h₄ := lt_of_not_ge (mt (below_iff z).mpr hz.2)
  have hk (x : ℝ) (hx : |x| ≤ R) : |x*(t-s)| ≤ R*|t-s| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  rw [abs_le]
  constructor
  · linarith only [h₃,h₄,(abs_le.mp (hk z.1 hz')).2]
  linarith only [h₁,h₂,(abs_le.mp (hk p.1 hp')).1]

theorem FastAt.local (h : FastAt ρ b s q) (hr : HorizontalBound ρ R) (hR : 0 ≤ R) :
    LocallyBoundedSlope b s := by
  obtain ⟨δ,hδ,hh⟩ := h.exchange
  refine ⟨R+1,by linarith,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hh] with t ht
  rcases eq_or_ne t s with he|he
  · subst t
    simp
  apply ((ht (mem_compl_singleton_iff.mpr he)).intercept_bound (by positivity) hr).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end Directions.Kinetic
