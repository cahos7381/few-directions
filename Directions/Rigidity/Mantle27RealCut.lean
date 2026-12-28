module

public import Directions.Rigidity.Mantle27WeakCross

/-!
# The limiting cut at an optimal real subdensity
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {A D f w : X → ℝ} {b M L : ℝ} {z e v : ℕ → X → ℝ}
  {K : X → X → ℝ} {J Q : ℕ → X → X → ℝ} {c r : ℕ → ℝ}
  {B : (X → ℝ) → (X → ℝ) → ℝ}

theorem NearHeights.real_limit (h : NearHeights μ A D b K w M J Q v e c r z L)
    {k : ℕ → ℕ} (hk : StrictMono k)
    (hf : Capped μ A b f) (hw : WeakTests μ (z ∘ k) f) :
    heightAt μ K A D w f = M := by
  have hu := h.base.continuous hw (fun n => (h.feasible _).fraction.box) hf.fraction.box
  have he := field_vanish (z := z) (e := e) (fun n => (h.shift n).field) h.field
    (fun n => (h.feasible n).fraction.box)
  have hc := (hu.add ((h.small.mul he).comp hk.tendsto_atTop)).add
    ((h.limit.mul h.small).comp hk.tendsto_atTop)
  rw [zero_mul,add_zero,mul_zero,add_zero] at hc
  refine le_antisymm (h.bound _ hf) (ge_of_tendsto hc ?_)
  refine Eventually.of_forall fun n => ?_
  have hi := (h.shift (k n)).upper h.base (h.feasible (k n)) (h.kernel _) (h.positive _).le
  have hj := (div_le_iff₀ (h.positive (k n))).mp (h.loss (k n))
  simp only [Function.comp_apply]
  linarith only [hi,hj]

/-- One subsequence suffices to find a real optimizer satisfying the cut. -/
theorem NearHeights.cut [IsSeparable μ] (h : NearHeights μ A D b K w M J Q v e c r z L)
   (hB : CrossTests μ Q B) :
   ∃ f, Capped μ A b f ∧ heightAt μ K A D w f = M ∧ B f D+B f A-B f f ≤ L := by
  obtain ⟨k,f,hk,hf,hw⟩ := Capped.weak_compact h.base.active h.feasible
  have hreal := h.real_limit hk hf hw
  have ht := CrossTests.tangent hB h.base.active h.base.retained
    (fun n => (h.shift n).field) h.field hk
    (z := z ∘ k) (fun n => (h.feasible _).fraction) hf.fraction hw
  refine ⟨f,hf,hreal,le_of_tendsto_of_tendsto ht (h.limit.comp hk.tendsto_atTop) ?_⟩
  refine Eventually.of_forall fun n => ?_
  have hu := (h.shift (k n)).tangent_loss h.base (h.symmetric _) hf
    (h.feasible (k n)) (fun u hc => (h.bound _ hc).trans_eq hreal.symm) (h.concave _) (h.positive _)
  rw [hreal] at hu
  exact hu.trans (h.loss (k n))

end Directions.Mantle
