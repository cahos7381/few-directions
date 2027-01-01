/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedGap

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable (C : IndexedSpokes) {i : ℤ} {a b : ℝ} {z : ℂ} {V : Finset ℝ}

/-- Moving the first summand outwards gives distinct earlier directions
in the same gap. -/
theorem first_rank_limit (H : Saturated (C.A i) (C.A (i+1)) V)
    (hz : ∀ x ∈ C.A i, code (x • C.p i + z) ∈ C.D)
    (hl : 0 < det (C.p i) (a • C.p i + z)) (hr : 0 < det (a • C.p i + z) (C.p (i+1))) :
    revIdx (C.A i) a ≤ revIdx V (C.angleRatio i (a • C.p i + z)) := by
  let f (x : ℝ) := C.angleRatio i (x • C.p i + z)
  rw [det_add_right,det_smul_right,det_self,mul_zero,zero_add] at hl
  have hmono : StrictMono f := by
    intro x y hxy
    simp only [f,angleRatio,det_add_left,det_smul_left,det_add_right,
      det_smul_right,det_self,mul_zero,zero_add]
    apply (div_lt_div_iff_of_pos_right hl).mpr
    linarith [mul_lt_mul_of_pos_right hxy (C.adj_pos i)]
  apply card_le_card_of_injOn f _ hmono.injective.injOn
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨C.angleRatio_mem H (hz _ hx) ?_ ?_,hmono h⟩
  · rwa [det_add_right,det_smul_right,det_self,mul_zero,zero_add]
  rw [det_add_left,det_smul_left] at hr ⊢
  linarith [mul_lt_mul_of_pos_right h (C.adj_pos i)]

/-- Moving the last summand outwards gives distinct later directions. -/
theorem last_rank_limit (H : Saturated (C.A i) (C.A (i+1)) V)
    (hz : ∀ x ∈ C.A (i+1), code (z + x • C.p (i+1)) ∈ C.D)
    (hl : 0 < det (C.p i) (z + b • C.p (i+1))) (hr : 0 < det (z + b • C.p (i+1)) (C.p (i+1))) :
    revIdx (C.A (i+1)) b ≤ idx V (C.angleRatio i (z + b • C.p (i+1))) := by
  let f (x : ℝ) := C.angleRatio i (z + x • C.p (i+1))
  rw [det_add_left,det_smul_left,det_self,mul_zero,add_zero] at hr
  have hp {x : ℝ} (h : b ≤ x) : 0 < det (C.p i) (z + x • C.p (i+1)) := by
    rw [det_add_right,det_smul_right] at hl ⊢
    linarith [mul_le_mul_of_nonneg_right h (C.adj_pos i).le]
  have hmono : StrictAntiOn f (Set.Ici b) := by
    intro x hx y hy hxy
    simp only [f,angleRatio,det_add_left,det_smul_left,det_self,mul_zero,add_zero]
    apply div_lt_div_of_pos_left hr (hp hx)
    rw [det_add_right,det_add_right,det_smul_right,det_smul_right]
    linarith [mul_lt_mul_of_pos_right hxy (C.adj_pos i)]
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨C.angleRatio_mem H (hz _ hx) (hp h.le) ?_,
      hmono (show b ∈ Set.Ici b from le_rfl) h.le h⟩
    rwa [det_add_left,det_smul_left,det_self,mul_zero,add_zero]
  exact hmono.injOn.mono (fun _ hx => (mem_filter.mp hx).2.le)

/-- An available direction strictly after a retained first-gap extreme. -/
theorem first_strict (H : Saturated (C.A i) (C.A (i+1)) V)
    (hz : C.angleRatio i z ∈ V) (hl : 0 < det (C.p i) z)
    (ha : a ∈ C.A i) (h : 0 < det (a • C.p i + C.p (i+1)) z) :
    C.d i ≤ revIdx V (C.angleRatio i z) + (idx (C.A i) a + 1) := by
  have hh : C.angleRatio i z < a / 1 := by
    rw [angleRatio,div_one,div_lt_iff₀ hl]
    rw [det_add_left,det_smul_left,det_swap z (C.p (i+1))] at h
    linarith
  have hr := idx_incr hz hh
  have he := H.rank ha (C.one _)
  have hf := H.full
  have := idx_add hz
  have := idx_add (C.one (i+1))
  unfold d
  omega

/-- An available direction strictly before a retained last-gap extreme. -/
theorem last_strict (H : Saturated (C.A i) (C.A (i+1)) V)
    (_hz : C.angleRatio i z ∈ V) (hl : 0 < det (C.p i) z)
    (hb : b ∈ C.A (i+1)) (h : 0 < det z (C.p i + b • C.p (i+1))) :
    C.d (i+1) ≤ idx V (C.angleRatio i z) + (idx (C.A (i+1)) b + 1) := by
  have hh : 1 / b < C.angleRatio i z := by
    rw [angleRatio,div_lt_div_iff₀ (C.pos hb) hl]
    rw [det_add_right,det_smul_right,det_swap (C.p i) z] at h
    linarith
  have hr := idx_incr (H.hit _ (C.one _) _ hb) hh
  have he := H.rank (C.one _) hb
  have := idx_add hb
  unfold d
  omega

end IndexedSpokes

end Directions.Critical
