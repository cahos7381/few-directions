module

public import Directions.Rigidity.Mantle27Away

/-!
# Countable maximization on a weakly dense family of feasible fractions
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {u : X → ℂ} {d : X → ℝ}
variable {f g A D w : X → ℝ} {K : X → X → ℝ} {S : Set ℂ} {b : ℝ}

variable {z : ℕ → X → ℝ}

structure DenseMask (μ : Measure X) (A : X → ℝ) (b : ℝ) (z : ℕ → X → ℝ) : Prop where
  feasible : ∀ n, Capped μ A b (z n)
  dense : ∀ f, Capped μ A b f → ∃ k : ℕ → ℕ, WeakTests μ (z ∘ k) f

theorem denseMask_exists [IsSeparable μ] (hb : ∃ f, Capped μ A b f) :
    ∃ z, DenseMask μ A b z := by
  obtain ⟨𝒜,hc,hd⟩ := exists_countable_measureDense μ
  have : Countable 𝒜 := hc.to_subtype
  let Y := {f : X → ℝ // Capped μ A b f}
  let V : Y → 𝒜 → ℝ := fun f S => ∫ x in S.val, f.val x ∂μ
  have : Nonempty (range V) := by
    obtain ⟨f,hf⟩ := hb
    exact ⟨⟨_,mem_range_self (f := V) ⟨f,hf⟩⟩⟩
  obtain ⟨r,hr⟩ := TopologicalSpace.exists_dense_seq (range V)
  choose q hq using fun n => (r n).property
  refine ⟨fun n => (q n).val,fun n => (q n).property,?_⟩
  intro f hf
  let y : Y := ⟨f,hf⟩
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp (hr ⟨_,mem_range_self (f := V) y⟩)
  choose k hk using ha
  refine ⟨k,WeakTests.of_dense hd (fun n => (q (k n)).property.fraction) hf.fraction ?_⟩
  intro S hs
  have hh := tendsto_pi_nhds.mp (continuous_subtypeVal.continuousAt.tendsto.comp ht)
    (⟨S,hs⟩ : 𝒜)
  exact hh.congr (fun n => congrFun (((hq (k n)).trans (congrArg Subtype.val (hk n))).symm) _)

def chosenValue (μ : Measure X) (K : X → X → ℝ) (A D w : X → ℝ)
    (z : ℕ → X → ℝ) :=
  ⨆ n, heightAt μ K A D w (z n)

theorem DenseMask.chosen_eq [IsSeparable μ] (hz : DenseMask μ A b z) (h : Surface μ K A D w) :
    chosenValue μ K A D w z = bestValue μ K A D w b := by
  have hb (n) := h.best_le (hz.feasible n)
  refine le_antisymm (ciSup_le hb) ?_
  obtain ⟨f,hf,he⟩ := h.attains (b := b) ⟨_,hz.feasible 0⟩
  obtain ⟨k,hk⟩ := hz.dense f hf
  rw [← he]
  apply le_of_tendsto (h.continuous hk (fun n => (hz.feasible _).fraction.box) hf.fraction.box)
  have hu : BddAbove (range (fun n => heightAt μ K A D w (z n))) :=
    ⟨_,forall_mem_range.mpr hb⟩
  exact Eventually.of_forall fun n => le_ciSup hu (k n)

end Directions.Mantle
