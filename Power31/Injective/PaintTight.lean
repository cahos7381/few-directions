/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintRadius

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

def empirical (F : Packet D) (n : ℕ) :=
  squareSample (move B).time (move B).space id (decorate L x (F.paint n)) (5*F.N n)

theorem empirical_tight (F : Packet D) (he : 0 < ε) :
    ∃ H, ∀ᶠ n in atTop, (F.empirical n:Measure (Scene B)).real (cavity B H)ᶜ ≤ ε := by
  obtain ⟨H,hH,h⟩ := F.tight ε he
  refine ⟨H,?_⟩
  filter_upwards [h,F.screens] with n hn hs
  obtain ⟨E,hE,he'⟩ := hn
  unfold empirical squareSample
  apply Empirical.card_up (cavity_closed B H).measurableSet he.le
    (F.scatter_small n he hE)
  rintro ⟨j,k⟩ h₁ h₂
  exact cavity_in hs hH he' (mem_product.mp h₁).1 (mem_product.mp h₁).2 h₂

theorem Trial.finite (h : F.Trial ν) :
    ∀ᵐ y ∂(ν:Measure (Scene B)), Walking.regular y 0 := by
  have ht : Tendsto F.empirical atTop (𝓝 ν) := h
  rw [ae_iff]
  by_contra hn
  obtain ⟨r,hr,hr'⟩ := exists_between (pos_iff_ne_zero.mpr hn)
  have hf := ne_of_lt (hr'.trans (lt_top_iff_ne_top.mpr (measure_ne_top _ _)))
  obtain ⟨H,hH⟩ := F.empirical_tight (ENNReal.toReal_pos hr.ne' hf)
  have he : r < (ν:Measure (Scene B)) (cavity B H)ᶜ :=
    hr'.trans_le (measure_mono (fun _ hy hh => hy (cavity_inside hh)))
  have hu := he.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht
    (cavity_closed B H).isOpen_compl)
  obtain ⟨n,h₁,h₂⟩ := (hH.and (eventually_lt_of_lt_liminf hu)).exists
  exact h₁.not_gt ((ENNReal.toReal_lt_toReal hf (measure_ne_top _ _)).mpr h₂)

def FiniteRow (y : Scene B) := ∀ i : ℤ, Walking.regular y (0,i)

theorem Trial.finite_row (h : F.Trial ν) :
    ∀ᵐ y ∂(ν:Measure (Scene B)), FiniteRow y := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [(h.stationary.root 0 i).quasiMeasurePreserving.ae h.finite] with y hy
  rw [Walking.regular,hue_root,hue_root] at hy
  exact hy

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
