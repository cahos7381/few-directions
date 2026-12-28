module

public import Directions.Reduction.Trace27Singleton

/-!
# Determining a product measure off the diagonal from separated open rectangles
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {μ ν : Measure ℝ} {M N : Measure (ℝ × ℝ)}

theorem ext_bounded_open [IsFiniteMeasure μ] (h : ∀ a b, μ (Ioo a b) = ν (Ioo a b)) :
    μ = ν := by
  let B := fun n : ℕ => Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1)
  apply Measure.ext_of_generateFrom_of_iUnion _ B
    (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Ioo_rat) Real.isPiSystem_Ioo_rat
  · rw [iUnion_eq_univ_iff]
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact ⟨n, by simp only [B, mem_Ioo]; constructor <;> linarith [abs_lt.mp hn]⟩
  · intro n
    have hn : -(n : ℚ) - 1 < (n : ℚ) + 1 := by linarith [Nat.cast_nonneg (α := ℚ) n]
    exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hn, by simp [B]⟩⟩⟩
  · intro n
    exact measure_ne_top _ _
  · intro s hs
    simp only [mem_iUnion, mem_singleton_iff] at hs
    obtain ⟨a, b, _, rfl⟩ := hs
    exact h _ _

theorem fst_cut (M : Measure (ℝ × ℝ)) {s : Set ℝ} (hs : MeasurableSet s) (t : Set ℝ) :
    ((M.restrict (univ ×ˢ t)).map Prod.fst) s = M (s ×ˢ t) := by
  rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
  congr 1
  ext p
  simp

theorem snd_cut (M : Measure (ℝ × ℝ)) (s : Set ℝ) {t : Set ℝ} (ht : MeasurableSet t) :
    ((M.restrict (s ×ˢ univ)).map Prod.snd) t = M (s ×ˢ t) := by
  rw [Measure.map_apply measurable_snd ht, Measure.restrict_apply (measurable_snd ht)]
  congr 1
  ext p
  simp [and_comm]

theorem ext_open_rect [IsFiniteMeasure M]
    (h : ∀ a b c d, M (Ioo a b ×ˢ Ioo c d) = N (Ioo a b ×ˢ Ioo c d)) :
    M = N := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [← fst_cut _ hs, ← fst_cut _ hs]
  suffices he : (M.restrict (univ ×ˢ t)).map Prod.fst =
      (N.restrict (univ ×ˢ t)).map Prod.fst by rw [he]
  apply ext_bounded_open
  intro a b
  rw [fst_cut _ measurableSet_Ioo, fst_cut _ measurableSet_Ioo,
    ← snd_cut _ _ ht, ← snd_cut _ _ ht]
  suffices he : (M.restrict (Ioo a b ×ˢ univ)).map Prod.snd =
      (N.restrict (Ioo a b ×ˢ univ)).map Prod.snd by rw [he]
  apply ext_bounded_open
  intro c d
  rw [snd_cut _ _ measurableSet_Ioo, snd_cut _ _ measurableSet_Ioo, h]

theorem ext_open_apart [IsFiniteMeasure M]
    (hm : M (diagonal ℝ) = 0) (hn : N (diagonal ℝ) = 0)
    (h : ∀ a b c d : ℝ, Apart (Ioo a b) (Ioo c d) →
      M (Ioo a b ×ˢ Ioo c d) = N (Ioo a b ×ˢ Ioo c d)) : M = N := by
  have he : M.restrict (diagonal ℝ)ᶜ = N.restrict (diagonal ℝ)ᶜ := by
    rw [off_diagonal_cover]
    apply Measure.restrict_iUnion_congr.mpr
    intro a
    apply Measure.restrict_iUnion_congr.mpr
    intro b
    by_cases hab : a < b
    case neg => simp [hab]
    simp only [hab, iUnion_true]
    have ha := apart_open (show (a : ℝ) < b by exact_mod_cast hab)
    rw [Measure.restrict_union_congr]
    constructor
    · apply ext_open_rect
      intro x y z w
      have hh := ha.mono (inter_subset_right (s := Ioo x y))
        (inter_subset_right (s := Ioo z w))
      rw [Ioo_inter_Iio, Ioo_inter_Ioi] at hh
      rw [Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioo),
        Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioo),
        prod_inter_prod, Ioo_inter_Iio, Ioo_inter_Ioi]
      exact h _ _ _ _ hh
    · apply ext_open_rect
      intro x y z w
      have hh := ha.symm.mono (inter_subset_right (s := Ioo x y))
        (inter_subset_right (s := Ioo z w))
      rw [Ioo_inter_Ioi, Ioo_inter_Iio] at hh
      rw [Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioo),
        Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioo),
        prod_inter_prod, Ioo_inter_Ioi, Ioo_inter_Iio]
      exact h _ _ _ _ hh
  rw [Measure.restrict_eq_self_of_ae_mem (s := (diagonal ℝ)ᶜ) (compl_mem_ae_iff.mpr hm),
    Measure.restrict_eq_self_of_ae_mem (s := (diagonal ℝ)ᶜ) (compl_mem_ae_iff.mpr hn)] at he
  exact he

end Trace
end Directions
