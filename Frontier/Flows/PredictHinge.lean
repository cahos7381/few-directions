/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.PredictList

/-!
# A necessary arithmetic event for every two-row short configuration
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
open Projection (spot)
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

open Projection

def Hinge (P : Finset ℂ) (H R : ℕ) (x y : ℂ) : Prop :=
  ∃ u ∈ P, x ≠ u ∧ u ≠ y ∧
    slope x u ∈ guesses P H (tick P x y) ∧
    ¬Angles.Close R (tick P x y) (tick P x u) ∧
    Angles.Close H (tick P x y) (tick P u y)

def hinges (P : Finset ℂ) (H R : ℕ) :=
  P.offDiag.filter fun e => Hinge P H R e.1 e.2

variable {H N : ℕ} {t i j : ℤ}

theorem Reads.hinge (hr : Reads x S w) (hd : (system B).Travelling x)
    (he : (system B).Separated x) (hi : i ∈ Tail.axis N) (hj : j ∈ Tail.axis N)
    (hv : (system B).speed x i ≠ (system B).speed x j) (H R : ℕ) :
    ∀ᶠ n in atTop, (system B).Duo x (bead S w n) N H i j →
      (bead S w n i,bead S w n j) ∈ hinges (S n).points H R := by
  let F := system B
  let t := F.contact x i j
  have ht : F.Near x H t i j := hd.stays hv (by simp [t,F])
  have hh : ∀ᶠ n in atTop, ∀ u ∈ Tail.axis N, u ≠ i → F.speed x u = F.speed x i →
      F.Near x H t u j → ¬Angles.Close R (col S w n t) (cut S w n i u) ∧
        Angles.Close H (col S w n t) (cut S w n u j) := by
    refine (eventually_all_finset _).mpr fun u _ => ?_
    by_cases hu : u ≠ i ∧ F.speed x u = F.speed x i ∧ F.Near x H t u j
    · filter_upwards [hr.remote he hu.1.symm hu.2.1.symm t R,hr.adjacent hu.2.2]
        with n h₁ h₂ _ _ _
      exact ⟨h₁,h₂⟩
    exact Eventually.of_forall fun _ h₁ h₂ h₃ => (hu ⟨h₁,h₂,h₃⟩).elim
  filter_upwards [hh,hr.bare hd N,hr.lists N H t,hr.cut_eq (hd.contacts hv),
    (eventually_all_finset (Tail.axis N)).mpr fun u _ => hr.mem u] with n hn hb hl hc hm hq
  obtain ⟨D,G,hp⟩ := hb
  obtain ⟨u,hu,h₁,h₂,h₃,h₄⟩ := hq
  have ha := hp.estimate he (S n).regular hm hi hu hj h₁.symm h₂.symm ht h₃ hl h₄
  obtain ⟨h₅,h₆⟩ := hn u hu h₁ h₂ h₃
  refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨hm _ hi,hm _ hj,hp.injective.ne hi hj ht.ne⟩,
    bead S w n u,hm _ hu,hp.injective.ne hi hu h₁.symm,hp.injective.ne hu hj h₃.ne,?_⟩
  change slope _ _ ∈ guesses _ H (cut S w n i j) ∧
    ¬Angles.Close R (cut S w n i j) (cut S w n i u) ∧
    Angles.Close H (cut S w n i j) (cut S w n u j)
  rw [hc]
  exact ⟨ha,h₅,h₆⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
