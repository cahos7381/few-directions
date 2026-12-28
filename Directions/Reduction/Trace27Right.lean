module

public import Directions.Reduction.Trace27Typical

/-!
# Right limits of the integrated rational cut densities
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {π : ℝ × ℝ → ℝ} {R s : ℝ}

theorem right_ae [IsFiniteMeasure ρ] (hp : Measurable π) (q : ℚ) :
    ∀ᵐ s : ℝ, ∀ u : ℝ, cuts ρ π s q < u → ∃ r : ℚ, q < r ∧ cuts ρ π s r < u := by
  let A := fun n : ℕ => Ioc (q:ℝ) ((q + width n:ℚ):ℝ)
  have ha (n : ℕ) : MeasurableSet (A n) := measurableSet_Ioc
  have hd : Antitone A := by
    intro i j h
    apply Ioc_subset_Ioc le_rfl
    simp only [Rat.cast_add]
    exact add_le_add le_rfl (width_anti h)
  have hz : (⋂ n,A n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have hl : (q : ℝ) < x := (mem_iInter.mp hx 0).1
    obtain ⟨n,hn⟩ := width_small (sub_pos.mpr hl)
    have hh := (mem_iInter.mp hx n).2
    rw [Rat.cast_add] at hh
    linarith
  have hj : ρ (Prod.fst ⁻¹' (⋂ n,A n)) = 0 := by rw [hz,preimage_empty,measure_empty]
  filter_upwards [normal_ae ρ π,tiny_push hp ha hd hj] with s h₀ hs
  intro u hu
  obtain ⟨n,hn⟩ := hs _ (sub_pos.mpr hu)
  have he := lt_add_of_pos_right q (width_pos n)
  refine ⟨_,he,?_⟩
  rw [h₀.split hp he.le]
  exact add_lt_of_lt_sub_left hn

theorem valid_ae [IsFiniteMeasure ρ] (hp : Measurable π)
    (hr : 0 ≤ R) (hb : HorizontalBound ρ R) :
    ∀ᵐ s : ℝ, Valid R (rate ρ π s univ) (cuts ρ π s) := by
  filter_upwards [normal_ae ρ π,ae_all_iff.mpr (fun q => right_ae (ρ := ρ) hp q)]
    with s hn hc
  refine ⟨hr,rate_nn _ _ _ _,?_,?_,?_,?_,hc⟩
  · intro q
    exact ⟨rate_nn _ _ _ _,hn.order hp (lower_mask q) (Or.inl rfl) (subset_univ _)⟩
  · intro q r h
    exact hn.order hp (lower_mask q) (lower_mask r) (Iic_subset_Iic.mpr (by exact_mod_cast h))
  · intro q h
    apply hn.zero hp (lower_mask q)
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hb] with p h'
    exact fun hz => not_lt.mpr (show p.1 ≤ (q:ℝ) from hz)
      (h.trans_le (abs_le.mp h').1)
  · intro q h
    apply hn.full (lower_mask q)
    filter_upwards [hb] with p h'
    exact (abs_le.mp h').2.trans h

theorem near_zero_ae [IsFiniteMeasure ρ] (hp : Measurable π)
    (h₀ : ∀ᵐ p ∂ρ, p.1 ≠ 0) :
    ∀ᵐ s : ℝ, ∀ ε : ℝ, 0 < ε → ∃ n, rate ρ π s (Ioc (-(width n:ℝ)) 0) < ε := by
  let A := fun n : ℕ => Ioc (-(width n:ℝ)) 0
  have ha (n : ℕ) : MeasurableSet (A n) := measurableSet_Ioc
  have hd : Antitone A := fun _ _ h => Ioc_subset_Ioc (neg_le_neg (width_anti h)) le_rfl
  have hz : ρ (Prod.fst ⁻¹' (⋂ n,A n)) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h₀] with p hp'
    intro hx
    have ht : p.1 ∈ ⋂ n,A n := hx
    have hl : p.1 < 0 := lt_of_le_of_ne (mem_iInter.mp ht 0).2 hp'
    obtain ⟨n,hn⟩ := width_small (neg_pos.mpr hl)
    have hh := (mem_iInter.mp ht n).1
    linarith
  exact tiny_push hp ha hd hz

end CutKernel

end Trace
end Directions
