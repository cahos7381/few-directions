/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintSum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

open Walking
variable {j k i t a₀ : ℤ} {y : Scene B} {ν : ProbabilityMeasure (Scene B)}

def Trial (F : Packet D) (ν : ProbabilityMeasure (Scene B)) := Trials x L F.N F.paint ν

theorem trial (F : Packet D) :
    ∃ ν : ProbabilityMeasure (Scene B), ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      (F.sub hφ.tendsto_atTop).Trial ν := by
  obtain ⟨ν,φ,hφ,h⟩ := Walking.subseq x L F.N F.paint
  exact ⟨ν,φ,hφ,h⟩

theorem Trial.stationary (h : F.Trial ν) : (move B).Stationary (ν:Measure (Scene B)) :=
  Trials.stationary h F.grows

theorem Trial.truth (h : F.Trial ν) (hx : Start L x) :
    ∀ᵐ y ∂(ν:Measure (Scene B)), TrueBase L y :=
  Trials.truth h F.grows hx

theorem Trial.small (h : F.Trial ν) (hx : Start L x) (hs : (system B).Stationary μ)
    (hr : ∀ᵐ y ∂(ν:Measure (Scene B)), Ready L y) :
    F.Sparse (Walking.center L x) := by
  intro ε hε q
  have hz := Trials.total_zero hs h F.grows hr
  filter_upwards [F.screens,hz.eventually_lt_const
    (show (0:ℝ) < ε/(q+1:ℝ) by positivity)] with n hn hu
  exact total_small hx.toNice hn hε q hu

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
