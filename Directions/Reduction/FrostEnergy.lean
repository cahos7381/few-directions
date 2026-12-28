module

public import Directions.Reduction.FrostJacobian

/-!
# All mutual logarithmic energies, uniformly on compact sets off the real axis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Frost

open MeasureTheory Filter
open scoped Classical Topology
variable {X : Type*} {C α r t : ℝ}

open Plex
variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {B D : ℝ}
  {ι : Type*} {L : Filter ι} [L.NeBot] {P A S : ι → Finset ℂ}
  {T : Set ℂ} {v z x : ℂ}

def energy (μ ν : Measure ℂ) (v : ℂ) := ∫ z, U ν v z ∂μ

def pairEnergy (n : ℕ) (S A : Finset ℂ) (v : ℂ) :=
  average n S (fun z => Real.log ‖jac A v z‖ / (n:ℝ))

theorem Cloud.on_compact (h : Cloud L P A μ C α B) (ht : IsCompact T)
    (hn : ∀ v∈T, v.im≠0) :
    Continuous (Function.uncurry (fun v : T => U μ v)) := by
  have hc := h.continuous_potential ht hn
  have ha : Continuous (fun p : T × ℂ => ((p.1:ℂ),p.2)) := by fun_prop
  exact hc.comp_continuous ha (fun p => ⟨p.1.2,Set.mem_univ _⟩)

theorem Cloud.uniform_energy (h : Cloud L P A μ C α B) (g : Cloud L P S ν C α B)
    (ht : IsCompact T) (hn : ∀ v∈T, v.im≠0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in L, ∀ v∈T, |pairEnergy (P i).card (S i) (A i) v - energy ν μ v| < ε := by
  have he' : 0<ε/3 := by positivity
  let : CompactSpace T := isCompact_iff_compactSpace.mp ht
  have hu := g.uniform isCompact_univ (h.on_compact ht hn) he'
  filter_upwards [g.sub,g.card_pos,h.uniform_jac ht hn he',hu] with i hs hp hj hm
  intro v hv
  have ha := average_error hp (card_le_card hs) he'.le (fun z hz => (hj v hv z (hs hz)).le)
  have hb := hm ⟨v,hv⟩ (Set.mem_univ _)
  change |average _ _ (U μ v) - energy ν μ v| < ε/3 at hb
  change |pairEnergy _ _ _ v - average _ _ (U μ v)| ≤ ε/3 at ha
  rw [abs_le] at ha
  rw [abs_lt] at hb ⊢
  constructor <;> linarith

theorem jac_bisum (n : ℕ) (S A : Finset ℂ) (hv : v.im≠0) :
    pairEnergy n S A v =
    (∑ z∈S, ∑ x∈A, Real.log (gap v z x)) / (n:ℝ)^2 := by
  have hx (z : ℂ) : ∑ x∈A.erase z, Real.log (gap v z x) = ∑ x∈A, Real.log (gap v z x) := by
    by_cases hz : z∈A
    · rw [←sum_erase_add _ (fun x => Real.log (gap v z x)) hz,gap_zero,Real.log_zero,add_zero]
    rw [erase_eq_of_notMem hz]
  unfold pairEnergy average
  simp_rw [log_jac hv A _ n]
  unfold potential average
  simp_rw [hx]
  rw [←sum_div,sq]
  ring

theorem pairEnergy_symm (n : ℕ) (S A : Finset ℂ) (hv : v.im≠0) :
    pairEnergy n S A v = pairEnergy n A S v := by
  rw [jac_bisum _ _ _ hv,jac_bisum _ _ _ hv,sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg Real.log (gap_symm ..)

theorem Cloud.energy_limit (h : Cloud L P A μ C α B) (g : Cloud L P S ν C α B)
    (hv : v.im≠0) :
    Tendsto (fun i => pairEnergy (P i).card (S i) (A i) v) L (𝓝 (energy ν μ v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.uniform_energy g (isCompact_singleton (x:=v))
    (by simpa using hv) he] with i hi
  exact (Real.dist_eq _ _).trans_lt (hi v rfl)

theorem Cloud.energy_symm (h : Cloud L P A μ C α B) (g : Cloud L P S ν C α B)
    (hv : v.im≠0) : energy ν μ v = energy μ ν v :=
  tendsto_nhds_unique_of_eventuallyEq (h.energy_limit g hv) (g.energy_limit h hv)
    (.of_forall fun _ => pairEnergy_symm _ _ _ hv)

theorem Cloud.energy_continuous (h : Cloud L P A μ C α B) (g : Cloud L P S ν C α B)
    (ht : IsCompact T) (hn : ∀ v∈T, v.im≠0) :
    ContinuousOn (energy ν μ) T := by
  let : CompactSpace T := isCompact_iff_compactSpace.mp ht
  exact continuousOn_iff_continuous_domRestrict.mpr (g.continuous_integral (h.on_compact ht hn))

end Frost

end Directions
