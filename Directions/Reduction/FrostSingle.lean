module

public import Directions.Reduction.FrostEnergy

/-!
# A single omitted gap costs sublinear logarithmic error
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Frost

open MeasureTheory Filter
open scoped Classical Topology
variable {X : Type*} {C α r t : ℝ}

open Plex
variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {B D : ℝ}
  {ι : Type*} {L : Filter ι} [L.NeBot] {P A S : ι → Finset ℂ}
  {T : Set ℂ} {v z x : ℂ}

theorem compact_log_bound (ht : IsCompact T) (B : ℝ) (hr : 0<r) :
    ∃ M : ℝ, ∀ v∈T, ∀ z : ℂ, ‖z‖≤B → ∀ x : ℂ, ‖x‖≤B →
      |smoothLog r (gap v z) x| ≤ M := by
  have hu := (ht.prod (isCompact_closedBall (0:ℂ) B)).prod (isCompact_closedBall (0:ℂ) B)
  obtain ⟨M,hM⟩ := hu.exists_bound_of_continuousOn
    (log_kernel_continuous gap_continuous hr).continuousOn
  refine ⟨M,fun v hv z hz x hx => ?_⟩
  rw [←Real.norm_eq_abs]
  exact hM ((v,z),x) ⟨⟨hv,by simpa using hz⟩,by simpa using hx⟩

omit [IsFiniteMeasure μ] [L.NeBot] in
theorem Cloud.single_gap (h : Cloud L P A μ C α B) (ht : IsCompact T)
    (hn : ∀ v∈T, v.im≠0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in L, ∀ v∈T, ∀ z∈P i, ∀ x∈P i,
      |Real.log (gap v z x) / ((P i).card:ℝ)| < ε := by
  have he' : 0<ε/4 := by positivity
  obtain ⟨D,hD,hd⟩ := compact_gain ht hn
  obtain ⟨r,hr,hdist⟩ := h.count.distorted hD he'
  obtain ⟨M,hM⟩ := compact_log_bound ht B hr
  have hw := (h.cast_size.const_div_atTop M).eventually (gt_mem_nhds he')
  filter_upwards [h.bound,hdist,h.card_pos,hw] with i hb hc hp hu
  intro v hv z hz x hx
  by_cases hne : x=z
  · simpa [hne,gap_zero] using he
  have hf := hc _ hz _ (singleton_subset_iff.mpr hx) _ (hd _ hv z) r hr le_rfl
  rw [erase_eq_of_notMem (by simp [Ne.symm hne]),sum_singleton] at hf
  have hg := cutoff_nonneg (r:=r) (gap_pos (hn _ hv) (Ne.symm hne))
  have hh := (div_lt_iff₀ hp).mp (show M / ((P i).card:ℝ) < ε/4 from hu)
  have h₀ := mul_pos he' hp
  have h₁ := abs_le.mp (hM v hv z (hb _ hz) x (hb _ hx))
  unfold smoothLog at h₁
  unfold cutoff at hg hf
  rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp,abs_lt]
  constructor <;> linarith [mul_pos he hp]

end Frost

end Directions
