module

public import Directions.Reduction.BandGapAtomNear

/-!
# A common sample radius preserving all separated sites and their direction classes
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

variable {P V S : Finset ℂ} {x y z u d : ℂ} {r δ : ℝ}

def Spaced (V : Finset ℂ) (r : ℝ) :=
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 4*r < dist x y

def Faithful (V : Finset ℂ) (r δ : ℝ) :=
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ a b : ℂ, dist x a < r → dist y b < r →
    dist (code (x-y)) (code (a-b)) < δ

theorem finite_spacing (V : Finset ℂ) :
    ∀ᶠ i in atTop, Spaced V (grain i) := by
  unfold Spaced
  refine (eventually_all_finset V).mpr fun x _ => (eventually_all_finset V).mpr fun y _ => ?_
  by_cases h : x = y
  · exact Eventually.of_forall fun _ h' => False.elim (h' h)
  have hs : Tendsto (fun i => 4 * grain i) atTop (𝓝 0) := by simpa using grain_limit.const_mul 4
  exact (hs.eventually_lt_const (dist_pos.mpr h)).mono fun _ hi _ => hi

theorem finite_faithful (V : Finset ℂ) (hd : 0 < δ) :
    ∀ᶠ i in atTop, Faithful V (grain i) δ := by
  unfold Faithful
  refine (eventually_all_finset V).mpr fun x _ => (eventually_all_finset V).mpr fun y _ => ?_
  by_cases h : x = y
  · exact Eventually.of_forall fun _ h' => False.elim (h' h)
  have hc : ContinuousAt (fun e : ℂ × ℂ => code (e.1-e.2)) (x,y) :=
    (code_cont (sub_ne_zero.mpr h)).comp (x := (x,y)) (f := fun e : ℂ × ℂ => e.1-e.2)
      (continuous_fst.sub continuous_snd).continuousAt
  obtain ⟨s,hs,hs'⟩ := Metric.continuousAt_iff.mp hc δ hd
  filter_upwards [grain_limit.eventually_lt_const hs] with i hi
  intro _ a b ha hb
  rw [dist_comm]
  exact hs' (x := (a,b)) (by
    rw [dist_comm, Prod.dist_eq]
    exact max_lt (ha.trans hi) (hb.trans hi))

theorem common_scale (V : Finset ℂ) :
    ∃ r δ : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < δ ∧ Spaced V r ∧
      Spaced (codes V) δ ∧ Faithful V r δ := by
  obtain ⟨k,hk⟩ := (finite_spacing (codes V)).exists
  obtain ⟨i,h₁,h₂⟩ := ((finite_spacing V).and (finite_faithful V (grain_range k).1)).exists
  exact ⟨_,_,(grain_range i).1,by linarith [(grain_range i).2],(grain_range k).1,h₁,hk,h₂⟩

end BandGap

end Directions
