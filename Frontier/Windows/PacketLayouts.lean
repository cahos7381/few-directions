/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketComplete

/-!
# Short regular layouts in every sufficiently deep genuine drawing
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
variable {P : ℕ → Finset ℂ} {D : ℕ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

theorem Reads.faithful (h : Reads x S w) (hd : (system B).Travelling x) (N : ℕ) :
    ∀ᶠ n in atTop, (system B).Faithful x (bead S w n) N := by
  let A := Tail.axis N
  let F := system B
  let Q := bead S w
  have aux : ∀ᶠ n in atTop, ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, ∀ l ∈ A,
      F.speed x i ≠ F.speed x j → F.speed x k ≠ F.speed x l →
      Q n j-Q n i = Q n l-Q n k → F.contact x i j = F.contact x k l := by
    refine (eventually_all_finset A).mpr fun i _ => (eventually_all_finset A).mpr fun j _ =>
      (eventually_all_finset A).mpr fun k _ => (eventually_all_finset A).mpr fun l _ => ?_
    by_cases h₁ : F.speed x i ≠ F.speed x j
    · by_cases h₂ : F.speed x k ≠ F.speed x l
      · filter_upwards [h.reflect (hd.contacts h₁) (ne_of_apply_ne _ h₂)] with n hn _ _ hu
        exact (h.single.contact_of (hn (congrArg code hu))).symm
      exact Eventually.of_forall fun _ _ h => (h₂ h).elim
    exact Eventually.of_forall fun _ h => (h₁ h).elim
  filter_upwards [aux] with n hn
  exact fun _ _ _ _ hi hj hk hl => hn _ hi _ hj _ hk _ hl

def Patches (x : State B) : Prop :=
  ∀ L C q l : ℕ, ∃ H : ℕ, ∀ᶠ T in atTop, ∀ {S : ℕ → Sheet B} {w : ℕ → Tail.Window},
    Reads x S w → ∀ᶠ n in atTop,
      q*((system B).uncovered x (bead S w n) L ((C+1)*T) T H l).card < T^2

theorem patches (hp : (system B).FiniteSpeeds x) (hd : (system B).Travelling x)
    (hs : (system B).Single x) (he : (system B).Separated x) : Patches x := by
  intro L C q l
  obtain ⟨H,hH⟩ := hp.patches hd hs he L C q l
  refine ⟨H,?_⟩
  filter_upwards [hH] with T hT S w hr
  filter_upwards [hr.bare hd ((C+1)*T),hr.faithful hd ((C+1)*T)] with n hn hf
  obtain ⟨F,G,hF⟩ := hn
  exact hT hF hf

theorem Weak.patches (e : Weak h φ ν) (hl : SlowLines P D) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬Injective ((system B).speed x) → Patches x := by
  filter_upwards [e.finite_speeds hl,e.typical,e.single] with x hf ht hs hn
  exact Drawing.patches (hf hn) ht.moves hs ht.separates

end Drawing

end Directions.BandGap.Lift.Rank.Wild
