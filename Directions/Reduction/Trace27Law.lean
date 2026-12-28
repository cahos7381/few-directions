module

public import Directions.Reduction.Trace27Dilate

/-!
# A separated Borel test of the ordinary edge disintegration
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace Chord

variable {ρ : Measure (ℝ × ℝ)} {B : ℝ × ℝ → Measure ℝ} {s h d : ℝ} {G E : Set ℝ}
    {U : Set (ℝ × ℝ)}

/-- The intercept is in the convention s*x-y, to match the projected field. -/
def label (p : Pair) := (direction p,-offset p)

def admissible (G : Set ℝ) := (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' G

def EdgeLaw (ρ : Measure (ℝ × ℝ)) (B : ℝ × ℝ → Measure ℝ) (G : Set ℝ) : Prop :=
  ∀ Φ : Pair → ENNReal, Measurable Φ →
    (∫⁻ p in direction ⁻¹' G, Φ (label p,axes p) ∂ρ.prod ρ) =
    ∫⁻ z in admissible G, ∫⁻ x, Φ (z,x) * ENNReal.ofReal (len x) ∂(B z).prod (B z) ∂parameterArea

def accepted (s h : ℝ) (E : Set ℝ) := square s h ∩ admissible Eᶜ

theorem accepted_meas (s h : ℝ) (he : MeasurableSet E) : MeasurableSet (accepted s h E) :=
  (square_meas _ _).inter (measurable_fst he.compl)

theorem label_accepted (s h : ℝ) (E : Set ℝ) (p : Pair) :
    label p ∈ accepted s h E ↔ p ∈ window s 0 h ∧ direction p ∈ Eᶜ := by
  change ((direction p ∈ Ioo (s-h) (s+h) ∧ -offset p ∈ Ioo (-h) h) ∧ direction p ∈ Eᶜ) ↔
    ((|direction p-s| < h ∧ |offset p-0| < h) ∧ direction p ∈ Eᶜ)
  simp only [mem_Ioo,abs_lt]
  apply and_congr_left
  intro _
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def inverse_test (s h : ℝ) (E : Set ℝ) (U : Set (ℝ × ℝ)) :=
  (accepted s h E ×ˢ U).indicator (fun p : Pair => ENNReal.ofReal (len p.2)⁻¹)

theorem inverse_meas (s h : ℝ) (he : MeasurableSet E) (hu : MeasurableSet U) :
    Measurable (inverse_test s h E U) := by
  apply Measurable.indicator _ ((accepted_meas _ _ he).prod hu)
  unfold len
  fun_prop

theorem inverse_original (s h : ℝ) (E : Set ℝ) (U : Set (ℝ × ℝ)) (p : Pair) :
    inverse_test s h E U (label p,axes p) = ENNReal.ofReal (kept s 0 h U E p) := by
  by_cases ha : label p ∈ accepted s h E
  · obtain ⟨hw,he⟩ := (label_accepted s h E p).mp ha
    rw [kept,indicator_of_mem (show p ∈ direction ⁻¹' Eᶜ from he)]
    by_cases hx : axes p ∈ U
    · rw [inverse_test,indicator_of_mem
        (show (label p,axes p) ∈ accepted s h E ×ˢ U from ⟨ha,hx⟩),
        physical,indicator_of_mem (show p ∈ (axes ⁻¹' U) ∩ window s 0 h from ⟨hx,hw⟩)]
    · rw [inverse_test,indicator_of_notMem
        (show (label p,axes p) ∉ accepted s h E ×ˢ U from fun h' => hx h'.2),
        physical,indicator_of_notMem
          (show p ∉ (axes ⁻¹' U) ∩ window s 0 h from fun h' => hx h'.1),
        ENNReal.ofReal_zero]
  · rw [inverse_test,indicator_of_notMem
      (show (label p,axes p) ∉ accepted s h E ×ˢ U from fun h' => ha h'.1)]
    by_cases he : direction p ∈ Eᶜ
    · have hn : p ∉ window s 0 h := fun hw => ha ((label_accepted s h E p).mpr ⟨hw,he⟩)
      rw [kept,indicator_of_mem (show p ∈ direction ⁻¹' Eᶜ from he),
        physical,indicator_of_notMem
          (show p ∉ (axes ⁻¹' U) ∩ window s 0 h from fun h' => hn h'.2),
        ENNReal.ofReal_zero]
    · rw [kept,indicator_of_notMem (show p ∉ direction ⁻¹' Eᶜ from he),ENNReal.ofReal_zero]

theorem inverse_slice (s h : ℝ) (E : Set ℝ) (hu : MeasurableSet U) (hd : 0 < d)
    (hg : Gap d U) (B : ℝ × ℝ → Measure ℝ) (z : ℝ × ℝ) :
    (∫⁻ x,inverse_test s h E U (z,x) * ENNReal.ofReal (len x) ∂(B z).prod (B z)) =
      (accepted s h E).indicator (fun z => ((B z).prod (B z)) U) z := by
  by_cases hz : z ∈ accepted s h E
  · rw [indicator_of_mem hz]
    have he (x : ℝ × ℝ) :
        inverse_test s h E U (z,x) * ENNReal.ofReal (len x) =
          U.indicator (fun _ => (1:ENNReal)) x := by
      by_cases hx : x ∈ U
      · have hp := hd.trans_le (hg _ hx)
        rw [inverse_test,indicator_of_mem
          (show (z,x) ∈ accepted s h E ×ˢ U from ⟨hz,hx⟩),indicator_of_mem hx]
        change ENNReal.ofReal (len x)⁻¹ * ENNReal.ofReal (len x) = 1
        rw [← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]
      · rw [inverse_test,indicator_of_notMem
          (show (z,x) ∉ accepted s h E ×ˢ U from fun h' => hx h'.2),
          zero_mul,indicator_of_notMem hx]
    simp_rw [he]
    rw [lintegral_indicator_const hu,one_mul]
  · have he (x : ℝ × ℝ) : inverse_test s h E U (z,x) = 0 :=
      indicator_of_notMem (show (z,x) ∉ accepted s h E ×ˢ U from fun h' => hz h'.1) _
    simp_rw [he,zero_mul]
    rw [lintegral_zero,indicator_of_notMem hz]

end Chord

end Trace
end Directions
