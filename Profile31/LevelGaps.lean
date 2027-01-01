/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.LevelLimit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

/-! Read the rank directly from horizontal differences at equal heights. -/

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}

def gaps (T : Finset Point) : Set ℂ :=
  {x | ∃ u∈T, ∃ w∈T, u.2=w.2 ∧ x=u.1-w.1}

def gapRank (T : Finset Point) (q : ℂ) :=
  Module.finrank ℚ⟮q⟯ (Submodule.span ℚ⟮q⟯ (gaps T))

theorem span_mul {S : Set ℂ} {x a : ℂ} (ha : a∈ℚ⟮q⟯)
    (hx : x∈Submodule.span ℚ⟮q⟯ S) : a*x∈Submodule.span ℚ⟮q⟯ S :=
  Submodule.smul_mem _ (⟨a,ha⟩ : ℚ⟮q⟯) hx

theorem twist_first (h : Base T p z) (hw : w.2=p.2) :
    twist p z w = (p.2/z.2-1)*(p.1-w.1) := by
  simp [twist,bracket,chart,hw,div_self (h.ext _ h.first)]

theorem twist_second (hw : w.2=z.2) :
    twist p z w = (p.2/z.2-1)*(p.2/z.2)*(z.1-w.1) := by
  simp only [twist,bracket,chart,hw]
  ring

theorem Two.twist_span (h : Two T p z) :
    Submodule.span ℚ⟮p.2/z.2⟯ (samples T p z : Set ℂ) ≤
      Submodule.span ℚ⟮p.2/z.2⟯ (gaps T) := by
  have hq := mem_adjoin_simple_self ℚ (p.2/z.2)
  have hn := sub_mem hq (one_mem _)
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  rcases h.levels w hw with he|he
  · rw [twist_first h.toBase he]
    exact span_mul hn (Submodule.subset_span ⟨_,h.first,_,hw,he.symm,rfl⟩)
  rw [twist_second he]
  exact span_mul (mul_mem hn hq) (Submodule.subset_span ⟨_,h.second,_,hw,he.symm,rfl⟩)

theorem Two.gaps_span (h : Two T p z) :
    Submodule.span ℚ⟮p.2/z.2⟯ (gaps T) ≤
      Submodule.span ℚ⟮p.2/z.2⟯ (samples T p z : Set ℂ) := by
  have hq := mem_adjoin_simple_self ℚ (p.2/z.2)
  have hn := sub_mem hq (one_mem _)
  apply Submodule.span_le.mpr
  rintro x ⟨u,hu,w,hw,he,rfl⟩
  change u.1-w.1 ∈ Submodule.span ℚ⟮p.2/z.2⟯ (samples T p z : Set ℂ)
  have hm (y : Point) (hy : y∈T) : twist p z y ∈
      Submodule.span ℚ⟮p.2/z.2⟯ (samples T p z : Set ℂ) :=
    Submodule.subset_span (mem_image_of_mem _ hy)
  have hh := sub_mem (hm w hw) (hm u hu)
  rcases h.levels w hw with hl|hl
  · rw [twist_first h.toBase hl,twist_first h.toBase (he.trans hl),←mul_sub,
      sub_sub_sub_cancel_left] at hh
    simpa only [inv_mul_cancel_left₀ (sub_ne_zero.mpr h.diff)] using span_mul (inv_mem hn) hh
  rw [twist_second hl,twist_second (he.trans hl),←mul_sub,sub_sub_sub_cancel_left] at hh
  simpa only [inv_mul_cancel_left₀ (mul_ne_zero (sub_ne_zero.mpr h.diff) h.nonzero)]
    using span_mul (inv_mem (mul_mem hn hq)) hh

theorem Two.rank (h : Two T p z) : dim T p z = gapRank T (p.2/z.2) := by
  unfold dim gapRank
  rw [le_antisymm h.twist_span h.gaps_span]

end Levels

end ComplexGap

end Directions.Critical
