module

public import Directions.Reduction.Trace27Invert

/-!
# Rational cut errors vanish along at least one arbitrarily thin window
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {π : ℝ × ℝ → ℝ} {X Y : Set ℝ} {s R : ℝ}

def push (ρ : Measure (ℝ × ℝ)) (π : ℝ × ℝ → ℝ) (X : Set ℝ) :=
  (ρ.restrict (Prod.fst ⁻¹' X)).map π

instance finite_push [IsFiniteMeasure ρ] (π : ℝ × ℝ → ℝ) (X : Set ℝ) :
    IsFiniteMeasure (push ρ π X) := by
  unfold push
  infer_instance

theorem push_total (ρ : Measure (ℝ × ℝ)) (hp : Measurable π) (X : Set ℝ) :
    push ρ π X univ = ρ (Prod.fst ⁻¹' X) := by
  rw [push,Measure.map_apply hp MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]

theorem push_mono (ρ : Measure (ℝ × ℝ)) (hp : Measurable π) (hi : X ⊆ Y) :
    push ρ π X ≤ push ρ π Y :=
  Measure.map_mono (Measure.restrict_mono (preimage_mono hi) le_rfl) hp

theorem push_add (ρ : Measure (ℝ × ℝ)) (hp : Measurable π)
    (hd : Disjoint X Y) (hy : MeasurableSet Y) :
    push ρ π (X ∪ Y) = push ρ π X + push ρ π Y := by
  unfold push
  rw [preimage_union,Measure.restrict_union (hd.preimage Prod.fst) (measurable_fst hy),
    Measure.map_add _ _ hp]

theorem tiny_density {η : ℕ → Measure ℝ} (ht : Tendsto (fun n => η n univ) atTop (𝓝 0)) :
    ∀ᵐ s : ℝ, ∀ ε : ℝ, 0 < ε → ∃ n, lineDensity (η n) s < ε := by
  let f := fun s => ⨅ n, ENNReal.ofReal (lineDensity (η n) s)
  have hm : Measurable f := Measurable.iInf fun _ =>
    (lineDensity_measurable _).ennreal_ofReal
  have hu : ∫⁻ s,f s = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto ht
    apply Eventually.of_forall
    intro n
    have hw := (η n).withDensity_rnDeriv_le volume univ
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at hw
    apply le_trans _ hw
    exact lintegral_mono fun s => (iInf_le (fun j => ENNReal.ofReal (lineDensity (η j) s)) n).trans
      ENNReal.ofReal_toReal_le
  filter_upwards [(lintegral_eq_zero_iff hm).mp hu] with s hs
  intro ε he
  by_contra! hn
  have hle : ENNReal.ofReal ε ≤ f s := le_iInf fun n => ENNReal.ofReal_le_ofReal (hn n)
  exact (ENNReal.ofReal_pos.mpr he).not_ge (hle.trans_eq hs)

theorem tiny_push [IsFiniteMeasure ρ] (hp : Measurable π)
    {A : ℕ → Set ℝ} (ha : ∀ n, MeasurableSet (A n)) (hd : Antitone A)
    (hz : ρ (Prod.fst ⁻¹' (⋂ n,A n)) = 0) :
    ∀ᵐ s : ℝ, ∀ ε : ℝ, 0 < ε → ∃ n, lineDensity (push ρ π (A n)) s < ε := by
  apply tiny_density
  simp_rw [push_total ρ hp]
  have hm : Antitone (fun n => Prod.fst ⁻¹' A n : ℕ → Set (ℝ × ℝ)) :=
    fun _ _ h => preimage_mono (hd h)
  have ht := tendsto_measure_iInter_atTop (μ := ρ)
    (fun n => (measurable_fst (ha n)).nullMeasurableSet) hm ⟨0,by finiteness⟩
  rw [← preimage_iInter,hz] at ht
  exact ht

def width (n : ℕ) : ℚ := 1 / (n + (1:ℚ))

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem width_real (n : ℕ) : (width n:ℝ) = Chord.precision n := by
  simp [width,Chord.precision]

theorem width_anti : Antitone (fun n => (width n:ℝ)) := by
  intro i j h
  simp only [width_real,Chord.precision]
  exact one_div_le_one_div_of_le (by positivity) (add_le_add (by exact_mod_cast h) le_rfl)

theorem width_small {ε : ℝ} (he : 0 < ε) : ∃ n : ℕ, (width n:ℝ) < ε := by
  simp only [width_real]
  exact (Chord.precision_limit.eventually (eventually_lt_nhds he)).exists

end CutKernel

end Trace
end Directions
