module

public import Directions.Rigidity.Trace27AngleDomain

/-!
# Every ordinary row with an atom is concentrated at that point
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}
variable {A : Set ℂ} {J X Y : Set ℝ} {r L : ℝ} {F : ℂ → ENNReal}
variable {α β γ : Measure ℝ}

variable {δ m : ℝ}

theorem atom_no_away [IsFiniteMeasure γ] (hs : WindowScreen {γ})
    (hx : γ {x} ≠ 0) (hd : 0 < δ) (hm : 0 < m)
    (ha : ∀ w,0 < w → w < δ → AwayMass γ δ m (x-w) x) : False := by
  have hx' : 0 < γ.real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
  let ε := γ.real {x} * m / 3
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨q,hq⟩ := exists_nat_gt (mass γ ^ 2 / ε)
  have hq' : 0 < (q:ℝ) := (div_nonneg (sq_nonneg _) he.le).trans_lt hq
  have h₁ : mass γ ^ 2 / q < ε :=
    (div_lt_iff₀ hq').mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hq)
  obtain ⟨B,hb,hu⟩ := hs δ m hd hm q (by exact_mod_cast hq')
  obtain ⟨t,ht,hw,h₂⟩ := rational_small hd he (show 0 ≤ B * mass γ ^ 2 by positivity)
  have h₃ := hu γ (mem_singleton γ) (x-t) x (by linarith) (ha t ht hw)
  have h₄ := mul_le_mul_of_nonneg_right
    (measureReal_mono (μ := γ) (show {x} ⊆ Ioc (x-t) x by
      rw [singleton_subset_iff]; exact ⟨by linarith,le_rfl⟩)) hm.le
  unfold ε at he h₁ h₂
  linarith only [h₁,h₂,h₃,h₄,he]

theorem atom_right [IsFiniteMeasure γ] (hs : WindowScreen {γ})
    (hx : γ {x} ≠ 0) (u : ℝ) (hu : x < u) : γ (Ioi u) = 0 := by
  by_contra h
  have hm : 0 < γ.real (Ioi u) := ENNReal.toReal_pos h (measure_ne_top _ _)
  exact atom_no_away hs hx (sub_pos.mpr hu) hm
    (fun _ _ _ => Or.inl ⟨u,by linarith,le_rfl⟩)

theorem atom_left [IsFiniteMeasure γ] (hs : WindowScreen {γ})
    (hx : γ {x} ≠ 0) (u : ℝ) (hu : u < x) : γ (Iic u) = 0 := by
  by_contra h
  have hm : 0 < γ.real (Iic u) := ENNReal.toReal_pos h (measure_ne_top _ _)
  exact atom_no_away hs hx (half_pos (sub_pos.mpr hu)) hm
    (fun _ _ _ => Or.inr ⟨u,by linarith,le_rfl⟩)

theorem atom_singleton [IsFiniteMeasure γ] (hs : WindowScreen {γ}) (hx : γ {x} ≠ 0) :
    ∀ᵐ y ∂γ,y = x := by
  have hr (q : ℚ) : ∀ᵐ y ∂γ,x < q → y ∉ Ioi (q : ℝ) := by
    by_cases h : x < q
    · exact (measure_eq_zero_iff_ae_notMem.mp (atom_right hs hx q h)).mono fun _ hu _ => hu
    exact ae_of_all _ fun _ h' => (h h').elim
  have hl (q : ℚ) : ∀ᵐ y ∂γ,(q:ℝ) < x → y ∉ Iic (q : ℝ) := by
    by_cases h : (q:ℝ) < x
    · exact (measure_eq_zero_iff_ae_notMem.mp (atom_left hs hx q h)).mono fun _ hu _ => hu
    exact ae_of_all _ fun _ h' => (h h').elim
  filter_upwards [ae_all_iff.mpr hr,ae_all_iff.mpr hl] with y h k
  by_contra hy
  rcases lt_or_gt_of_ne hy with t|t
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn t
    exact k q hq' hq.le
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn t
  exact h q hq hq'

end LayerBridge

end Trace
end Directions
