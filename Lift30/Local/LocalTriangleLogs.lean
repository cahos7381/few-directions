module

public import Lift30.Local.LocalNeighbors
public import Lift30.Local.LocalPartnerLog

/-! # The deterministic lower bound for repeated logarithmic distances -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Directions.LatticeGap Rank
namespace LocalTriangle

theorem similar.log {a b : ℝ} (h : similar a b) (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ Real.log 2 := by
  have h₁ := Real.log_le_log ha h.1
  have h₂ := Real.log_le_log hb h.2
  rw [Real.log_mul (by norm_num) hb.ne'] at h₁
  rw [Real.log_mul (by norm_num) ha.ne'] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

variable {Ω E : Type*} [NormedField E] {F : Flow Ω}
  {V : Ω → ℤ → E} {A : Ω → ℤ → ℝ} {ω : Ω}

def nearLog (F : Flow Ω) (A : Ω → ℤ → ℝ) (ω : Ω) (i j k : ℤ) :=
  |A (F.space.move i ω) j - A (F.space.move i ω) k| ≤ Real.log 2

def count (F : Flow Ω) (A : Ω → ℤ → ℝ) (d n : ℕ) (ω : Ω) :=
  (records (ranks n) (Tail.axis (d*n)) (nearLog F A ω)).card

theorem log_pairs (hinj : Function.Injective (V ω)) {p : Profile}
    (hp : Tail.RankInput p.grid p.V p.U p.T)
    (hs : ∀ t i k, F.Swap ω t i k ↔ i ≠ k ∧ p.grid.hit i k = t)
    (hb : ∀ i, ∃ b : ℝ, ∀ j l, F.Swap ω j i l →
      mateLog F V (F.space.move i ω) j = Real.log ‖V ω l-V ω i‖ + b) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ n in atTop, n^3 ≤ 3 * count F (mateLog F V) d n ω := by
  obtain ⟨d,hd,hg⟩ := neighbors hp
  refine ⟨d,hd,?_⟩
  filter_upwards [hg] with n hn
  obtain ⟨B,hB⟩ := hn
  refine hB.dense.count p.grid (V ω) (LocalEdge p.grid (Tail.axis (d*n))) hB.edge
    (fun _ _ he => he) ?_
  intro i j k hij hik hl
  obtain ⟨b,he⟩ := hb i
  unfold nearLog
  rw [he _ j ((hs _ _ _).mpr ⟨hij.1,rfl⟩),he _ k ((hs _ _ _).mpr ⟨hik.1,rfl⟩),
    add_sub_add_right_eq_sub,← dist_eq_norm,← dist_eq_norm]
  exact hl.log (dist_pos.mpr (hinj.ne hij.1.symm)) (dist_pos.mpr (hinj.ne hik.1.symm))

end LocalTriangle

open LocalTriangle
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E] [MeasurableSpace E]
  {μ : Measure Ω} {F : Flow Ω} {P : Ω → Profile} {V : Ω → ℤ → E}

theorem LocalRowLaw.log_pairs (h : LocalRowLaw F μ P) (hV : LocalHorizontal F μ V) :
    ∀ᵐ ω ∂μ, ∃ d : ℕ, 0 < d ∧ ∀ᶠ n in atTop,
      n^3 ≤ 3 * LocalTriangle.count F (mateLog F V) d n ω := by
  obtain ⟨_,_,hr⟩ := h.represents
  filter_upwards [h.input,hr.contact,hV.injective,hV.mateLog_space] with ω hp hs hi hb
  exact LocalTriangle.log_pairs hi hp hs hb

end Directions.BandGap.Lift
