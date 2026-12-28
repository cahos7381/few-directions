module

public import Directions.Reduction.BandGapTangentChart

/-!
# A finite list of slope cuts resolves the entire circle of directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {L Q : ℕ} {T : Finset ℝ}
variable {e f : ℂ × ℂ}

def Resolves (T : Finset ℝ) (δ : ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → δ ≤ dist (wrap x) (wrap y) → ∃ t ∈ T, x ≤ t ∧ t ≤ y

theorem finite_cuts {δ : ℝ} (hd : 0 < δ) : ∃ T, Resolves T δ := by
  let M := 8/δ
  have hm : 0 < M := by unfold M; positivity
  have htail (x : ℝ) (h : M ≤ |x|) : dist (wrap x) (-1) < δ/2 := by
    have hf := (mul_le_mul_of_nonneg_left h (dist_nonneg (x := wrap x) (y := -1))).trans
      (chart_tail x)
    unfold M at hf
    rw [← mul_div_assoc, div_le_iff₀ hd] at hf
    linarith
  obtain ⟨U,_,hu,hcover⟩ := (isCompact_Icc (a := -M) (b := M)).finite_cover_balls
    (show 0 < δ/4 by positivity)
  refine ⟨insert (-M) (insert M hu.toFinset), ?_⟩
  intro x y hxy hsep
  have hmid : -M ≤ y ∧ x ≤ M := by
    have ht := dist_triangle (wrap x) (-1) (wrap y)
    rw [dist_comm (-1) (wrap y)] at ht
    constructor
    · by_contra! h
      linarith [htail x (by linarith [neg_le_abs x]), htail y (by linarith [neg_le_abs y])]
    · by_contra! h
      linarith [htail x (by linarith [le_abs_self x]), htail y (by linarith [le_abs_self y])]
  by_cases h₁ : x ≤ -M
  · exact ⟨-M, mem_insert_self .., h₁, hmid.1⟩
  by_cases h₂ : M ≤ y
  · exact ⟨M, mem_insert_of_mem (mem_insert_self ..), hmid.2, h₂⟩
  have hx : (x+y)/2 ∈ Set.Icc (-M) M := ⟨by linarith, by linarith⟩
  obtain ⟨t,ht,hc⟩ := Set.mem_iUnion₂.mp (hcover hx)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hc
  have hdist := hsep.trans (chart_chord x y)
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hdist
  exact ⟨t, mem_insert_of_mem (mem_insert_of_mem (hu.mem_toFinset.mpr ht)), by linarith, by linarith⟩

theorem code_slope_off (hp : Regular P) (he : e ∈ P.offDiag) :
    wrap (slope e.1 e.2) = code (e.2-e.1) := by
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp he
  rcases lt_or_gt_of_ne (hp.re_ne hx hy hn) with h|h
  · exact slope_code h
  · rw [slope_symm, slope_code h, code_sub_swap]

theorem block_close {δ : ℝ} (hp : Regular P) (he : e ∈ P.offDiag) (hf : f ∈ P.offDiag)
    (ht : Resolves T δ) (hc : groupOf P L e ∉ cutBlocks P L T)
    (hg : groupOf P L e = groupOf P L f) :
    dist (code (e.2-e.1)) (code (f.2-f.1)) < δ := by
  by_contra! h
  rw [← code_slope_off hp he, ← code_slope_off hp hf] at h
  rcases le_total (slope e.1 e.2) (slope f.1 f.2) with h₁|h₁
  · obtain ⟨t,ht,hx,hy⟩ := ht _ _ h₁ h
    exact cut_between hc hg ht hx hy
  rw [dist_comm] at h
  obtain ⟨t,ht,hx,hy⟩ := ht _ _ h₁ h
  exact cut_between (by rw [← hg]; exact hc) hg.symm ht hx hy

end BandGap

end Directions
