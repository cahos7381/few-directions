module

public import Directions.Reduction.BandGapTangentObservable

/-!
# Compact projections detecting nonisolated points with the same observation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

/-- The two edges have the same observer and are parallel, in closed form. -/
def commonLine (e f : ℂ × ℂ) : Prop :=
  e.1 = f.1 ∧ (e.2-e.1) * conj (f.2-f.1) = (f.2-f.1) * conj (e.2-e.1)

theorem commonLine_code (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) :
    commonLine e f ↔ e.1 = f.1 ∧ code (e.2-e.1) = code (f.2-f.1) := by
  have hn : conj (e.2-e.1) ≠ 0 := by simpa only [map_ne_zero] using sub_ne_zero.mpr he.symm
  have hm : conj (f.2-f.1) ≠ 0 := by simpa only [map_ne_zero] using sub_ne_zero.mpr hf.symm
  rw [commonLine, code, code, div_eq_div_iff hn hm]

def linked (r δ : ℝ) (e f : ℂ × ℂ) : Prop :=
  commonLine e f ∧ δ ≤ ‖f.2-f.1‖ ∧ δ ≤ ‖f.2-e.2‖ ∧ ‖f.2-e.2‖ ≤ r

def mates (K : Set (ℂ × ℂ)) (r δ : ℝ) :=
  Prod.fst '' ((K ×ˢ K) ∩ {a | linked r δ a.1 a.2})

theorem linked_closed (r δ : ℝ) :
    IsClosed {a : (ℂ × ℂ) × (ℂ × ℂ) | linked r δ a.1 a.2} := by
  have hx : Continuous (fun a : (ℂ × ℂ) × (ℂ × ℂ) => a.1.2 - a.1.1) :=
    continuous_fst.snd.sub continuous_fst.fst
  have hy : Continuous (fun a : (ℂ × ℂ) × (ℂ × ℂ) => a.2.2 - a.2.1) :=
    continuous_snd.snd.sub continuous_snd.fst
  have hz : Continuous (fun a : (ℂ × ℂ) × (ℂ × ℂ) => a.2.2 - a.1.2) :=
    continuous_snd.snd.sub continuous_fst.snd
  have hh := isClosed_eq (hx.mul (continuous_conj.comp hy)) (hy.mul (continuous_conj.comp hx))
  exact ((isClosed_eq continuous_fst.fst continuous_snd.fst).inter hh).inter
    ((isClosed_le continuous_const hy.norm).inter
      ((isClosed_le continuous_const hz.norm).inter (isClosed_le hz.norm continuous_const)))

theorem mates_compact (hk : IsCompact K) (r δ : ℝ) : IsCompact (mates K r δ) :=
  ((hk.prod hk).inter_right (linked_closed r δ)).image continuous_fst

theorem mem_mates : e ∈ mates K r δ ↔ e ∈ K ∧ ∃ f ∈ K, linked r δ e f := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨⟨ha,hb⟩,h⟩,rfl⟩
    exact ⟨ha,b,hb,h⟩
  rintro ⟨ha,b,hb,h⟩
  exact ⟨(e,b), ⟨⟨ha,hb⟩,h⟩, rfl⟩

end BandGap

end Directions
