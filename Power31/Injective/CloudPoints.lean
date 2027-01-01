/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.CloudTight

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

def far : MacroPoint := (20,0,0,0)
def point (F : Packet D) (n : ℕ) (p : people x L) : MacroPoint :=
  (high x L p/F.N n,along x L p,F.A n p,F.U n p)

def screened (F : Packet D) (n : ℕ) (p : people x L) :=
  |high x L p| ≤ 12*F.N n

def site (F : Packet D) (n : ℕ) (i : ℤ) : MacroPoint :=
  if hi : i ∈ people x L then
    if F.screened n ⟨i,hi⟩ then F.point n ⟨i,hi⟩ else far
  else far

abbrev horizon (F : Packet D) (n : ℕ) := Tail.axis (D.A*F.N n)

theorem horizon_nonempty (F : Packet D) (n : ℕ) : (F.horizon n).Nonempty :=
  ⟨0,on_axis.mpr (by simp)⟩

def law (F : Packet D) (n : ℕ) : ProbabilityMeasure MacroPoint :=
  sample (F.horizon n) (F.horizon_nonempty n) (F.site n)

abbrev size (F : Packet D) (n : ℕ) : ℝ := (F.N n:ℝ)
theorem size_pos (F : Packet D) (n : ℕ) : 0 < F.size n := by exact_mod_cast F.pos n
theorem size_one (F : Packet D) (n : ℕ) : 1 ≤ F.size n := by
  exact_mod_cast (show 1 ≤ F.N n from F.pos n)

theorem size_grows (F : Packet D) : Tendsto F.size atTop atTop :=
  tendsto_natCast_atTop_atTop.comp F.grows

theorem horizon_scale (F : Packet D) (n : ℕ) :
    F.size n ≤ ((F.horizon n).card:ℝ) ∧ ((F.horizon n).card:ℝ) ≤ 3*D.A*F.size n := by
  change (F.N n:ℝ) ≤ ((Tail.axis _).card:ℝ) ∧ _ ≤ 3*D.A*(F.N n:ℝ)
  unfold horizon
  rw [Tail.size_axis]
  have h : 1 ≤ D.A := D.axis
  have hn : 1 ≤ F.N n := F.pos n
  exact_mod_cast (show F.N n ≤ 2*(D.A*F.N n)+1 ∧ 2*(D.A*F.N n)+1 ≤ 3*D.A*F.N n by
    constructor <;> nlinarith)

theorem stages (F : Packet D) : ∀ᶠ n in atTop, D.Stage (F.N n) := F.grows.eventually D.stages

theorem site_of (hp : F.screened n p) : F.site n p = F.point n p := by
  simp only [site,dite_eq_left p.property,Subtype.coe_eta,ite_eq_left hp]

theorem site_ne {i : ℤ} (h : F.site n i ≠ far) :
    ∃ p : people x L, p.val = i ∧ F.screened n p ∧ F.site n i = F.point n p := by
  by_cases hi : i ∈ people x L
  · by_cases hp : F.screened n ⟨i,hi⟩
    · exact ⟨⟨i,hi⟩,rfl,hp,site_of hp⟩
    simp only [site,dite_eq_left hi,ite_eq_right hp,ne_eq,not_true_eq_false] at h
  simp only [site,dite_eq_right hi,ne_eq,not_true_eq_false] at h

theorem on_screen (h : D.Stage (F.N n)) (hp : F.screened n p) : p.val ∈ F.horizon n :=
  core_axis (h.inner (by unfold screened at hp; linarith only [hp,h.pos]))

theorem screened_iff : F.screened n p ↔ |(F.point n p).1| ≤ 12 := by
  change |high x L p| ≤ 12*F.size n ↔ |high x L p/F.size n| ≤ 12
  rw [abs_div,abs_of_pos (F.size_pos n),div_le_iff₀ (F.size_pos n)]

def AlongLimit (F : Packet D) (π : ProbabilityMeasure MacroPoint) :=
  Tendsto F.law atTop (𝓝 π)

theorem AlongLimit.sub (h : F.AlongLimit π) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    (F.sub hφ).AlongLimit π := h.comp hφ

theorem law_card (F : Packet D) (n : ℕ) {U : Set MacroPoint} (hu : MeasurableSet U) :
    (F.law n:Measure MacroPoint).real U =
      (((F.horizon n).filter fun i => F.site n i ∈ U).card:ℝ)/(F.horizon n).card :=
  Empirical.card _ _ _ hu

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
