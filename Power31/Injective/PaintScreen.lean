/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintRead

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

abbrev span (F : Packet D) (n : ℕ) := Tail.axis (5*F.N n)

theorem in_span : j ∈ F.span n ↔ |(j:ℝ)| ≤ 5*F.size n := by
  simp only [span,axis_le_real,Nat.cast_mul,Nat.cast_ofNat,size]

structure Screen (F : Packet D) (n : ℕ) : Prop where
  stage : D.Stage (F.N n)
  tim : ∀ j ∈ F.span n, |time x j| ≤ 6*F.size n
  covers : ∀ j, |F.stamp n j| < 2 → j ∈ F.span n
  low : ∀ j ∈ F.span n, ∀ i, (system B).rank x j i ∈ F.span n →
    |current x j i| ≤ 6*F.size n
  wide : ∀ j ∈ F.span n, ∀ i, F.mask n j i ≠ 0 →
    (system B).rank x j i ∈ F.span n

theorem screens (F : Packet D) : ∀ᶠ n in atTop, F.Screen n := by
  filter_upwards [F.stages,F.grows.eventually (D.drawn.time_growth.uniform 5 one_pos),
    F.grows.eventually (D.drawn.uniform 5 one_pos)] with n h ht hu
  have hn := F.size_pos n
  refine ⟨h,?_,?_,?_,?_⟩
  · intro j hj
    have hj' := in_span.mp hj
    have he := ht j (.inl hj')
    rw [abs_sub_comm] at he
    linarith only [compare he hj']
  · intro j hj
    rw [stamp,abs_div,abs_of_pos hn,div_lt_iff₀ hn] at hj
    have hh : |time x j| ≤ 5*F.size n := by linarith
    exact in_span.mpr (by linarith only [compare (ht j (.inr hh)) hj.le,hn])
  · intro j hj i hi
    have hi' := in_span.mp hi
    exact (compare (hu j (in_span.mp hj) i (.inl hi')) hi').trans (by linarith)
  intro j hj i hi
  have hc : |current x j i| < (1/2)*F.size n := by
    by_contra! hh
    apply hi
    apply Score.cut_zero
    rw [abs_div,abs_of_pos hn,le_div_iff₀ hn]
    exact hh
  have he := hu j (in_span.mp hj) i (.inr (by linarith))
  rw [abs_sub_comm] at he
  exact in_span.mpr (by linarith only [compare he hc.le,hn])

theorem Screen.stamp_le (h : F.Screen n) (hj : j ∈ F.span n) : |F.stamp n j| ≤ 6 := by
  rw [stamp,abs_div,abs_of_pos (F.size_pos n),div_le_iff₀ (F.size_pos n)]
  exact h.tim _ hj

theorem Screen.on (h : F.Screen n) (hj : j ∈ F.span n)
    (hp : (system B).rank x j p ∈ F.span n) : F.screened n p := by
  have hu := h.low _ hj p hp
  rw [coefficient D.large.pos,abs_mul,abs_of_pos D.large.pos] at hu
  have hv := (le_mul_of_one_le_left (abs_nonneg _) D.large.one).trans hu
  have ht : |time x j * along x L p| ≤ 6*F.size n := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (along_lt ..).le).trans (h.tim _ hj)
  unfold screened
  linarith only [abs_sub_abs_le_abs_sub (high x L p) (time x j * along x L p),hv,ht]

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
