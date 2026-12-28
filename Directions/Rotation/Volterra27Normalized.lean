module

public import Directions.Rotation.Volterra27Fold

/-!
# The normalized obstruction using only equal-rank pairs of tails
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {f g : ℝ → ℝ} {D c : ℝ} {p n : Measure ℝ}

/-- The only tests used are the whole slice and pairs of equal rank lengths
at most 13/25. -/
def QuantileTests (f g : ℝ → ℝ) : Prop :=
  ∀ m : ℝ, (m = 1 ∨ m ∈ Icc (0:ℝ) (13/25)) → ∀ t ∈ Ioo (0:ℝ) m,
    PassAt 1 (slice f g) (posTail f m) (negTail g m) t

theorem Shape.normalized (h : Shape f g) (hc : QuantileTests f g) :
    (∫ u in (0:ℝ)..1, f u) ≤ 45961/69880 := by
  let D := ∫ u in (0:ℝ)..1, f u
  have hd : (∫ u in (0:ℝ)..1, average f g u) = D := by
    rw [average_integral h.mono h.mono',← h.equal]
    unfold D
    ring
  rcases le_or_gt D (5/8) with hsmall|hbig
  · exact hsmall.trans (by norm_num)
  have he : average f g 1 ≤ 1 := by unfold average; linarith only [h.cap,h.cap']
  have hz : 0 ≤ average f g 0 := div_nonneg h.order (by norm_num)
  have w := window_of_mean (average_mono h.mono h.mono') he (hd.ge.trans' hbig.le)
  have hw := h.whole_lower (t := 1697/5000) (by norm_num) (hc _ (.inl rfl) _ (by norm_num))
  rw [show total (average f g) 1 = D by unfold total; rw [sub_self, hd]] at hw
  refine whole_bound w hz (w.medians ?_) hd hw
  intro m hm t ht
  exact h.scalar_test ⟨hm.1,hm.2.trans (by norm_num)⟩ (hc m (.inr hm) t ht)

/-- Tests at every pair of upper and lower half-lines around the separating
point. The measure is n+p and the endpoint budget is one. -/
def SplitTests (p n : Measure ℝ) (c : ℝ) : Prop :=
  ∀ a b : ℝ, c ≤ a → b ≤ c → ∀ t : ℝ, 0 < t →
    t < mass (p.restrict (Ioi a)) + mass (n.restrict (Iio b)) →
    PassAt 1 (n+p) (p.restrict (Ioi a)) (n.restrict (Iio b)) t

theorem split_bound [IsFiniteMeasure p] [IsFiniteMeasure n]
    [NullSingletonClass p] [NullSingletonClass n]
    (hp : ∀ᵐ x ∂p, c < x ∧ x ≤ 1) (hn : ∀ᵐ x ∂n, x < c ∧ -x ≤ 1)
    (hpm : mass p = 1 / 2) (hnm : mass n = 1 / 2)
    (hpf : 2*first p = D) (hnf : 2*first n = -D)
    (ht : SplitTests p n c) : D ≤ 45961/69880 := by
  obtain ⟨f,hf,hfi,hfe,hft⟩ := upper_quantile hpm hp
  obtain ⟨g,hg,hgi,hge,hgt⟩ := lower_quantile hnm hn
  have p₁ := law_first (portion_law hf.measurable _) zero_le_one
  have n₁ := law_first (portion_law (f := fun u => -g u) hg.measurable.neg _) zero_le_one
  change 2*first (upper f 0) = _ at p₁
  change 2*first (lower g 0) = _ at n₁
  rw [hfe,hpf] at p₁
  rw [hge,hnf,intervalIntegral.integral_neg] at n₁
  have h : Shape f g := ⟨hf,hg,by linarith only [(hfi 0).1,(hgi 0).1],
    (hfi 1).2,(hgi 1).2,by linarith only [p₁,n₁]⟩
  rw [p₁]
  apply h.normalized
  intro m hm t ht'
  have hm' : m ∈ Icc (0:ℝ) 1 := by
    rcases hm with h'|h'
    · rw [h']; exact ⟨zero_le_one,le_rfl⟩
    exact ⟨h'.1,h'.2.trans (by norm_num)⟩
  have hr : 1-m ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hm'.2,sub_le_self _ hm'.1⟩
  have hu : t < mass (p.restrict (Ioi (f (1-m)))) + mass (n.restrict (Iio (-g (1-m)))) := by
    rw [hft _ hr,hgt _ hr,pos_mass hf hm'.1,neg_mass hg hm'.1]
    linarith only [ht'.2]
  have hc := ht _ _ (hfi (1-m)).1 (by linarith only [(hgi (1-m)).1]) t ht'.1 hu
  rw [hft _ hr,hgt _ hr,← hfe,← hge] at hc
  exact hc

end Directions.Volterra
