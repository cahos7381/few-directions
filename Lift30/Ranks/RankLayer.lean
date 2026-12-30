/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankRotation

/-!
# A clock with a bounded number of labels per physical direction

Only the auxiliary clock must increase strictly. All crossing equations
refer to the physical clock, which may be constant on short runs.
-/

@[expose] public section
noncomputable section
open Filter Function
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

structure Layered (θ : Ratios) (t : Clock) : Prop where
  weak : ∀ {i j : ℤ}, i ≤ j → ∀ᶠ n in atTop, t n i ≤ t n j
  apart : ∃ B : ℕ, ∀ i j : ℤ, (B:ℤ) ≤ |i-j| → ∀ᶠ n in atTop, t n i ≠ t n j
  data : ∃ (s : Clock) (ε : ℕ → ℝ), Observes θ s ∧ (∀ᶠ n in atTop, 0 ≤ ε n) ∧
    (∀ i j : ℤ, ∀ᶠ n in atTop, s n i-s n j = t n i-t n j+((i:ℝ)-j)*ε n) ∧
    ∃ a b : ℤ, (∀ᶠ n in atTop, t n a < t n b) ∧
      Tendsto (fun n => ε n/(t n b-t n a)) atTop (𝓝 0)

namespace Layered

variable {θ θ' : Ratios} {t s : Clock} {j e h : ℤ} {ε : ℕ → ℝ}

theorem observes (h : Layered θ t) : ∃ s, Observes θ s := by
  obtain ⟨s,_,hs,_⟩ := h.data
  exact ⟨s,hs⟩

theorem move (h : Layered θ t) (hr : Rotated θ θ' j) :
    Layered θ' (fun n a => t n (j+a)) := by
  obtain ⟨B,hB⟩ := h.apart
  obtain ⟨s,ε,hs,hε,hf,a,b,hl,ht⟩ := h.data
  refine ⟨fun {_ _} hlt => h.weak (by omega),⟨B,?_⟩,
    fun n i => s n (j+i), ε,⟨fun {_ _} hlt => hs.strict (by omega),?_⟩,hε,?_,a-j,b-j,?_⟩
  · intro x y hxy
    exact hB (j+x) (j+y) (by rwa [add_sub_add_left_eq_sub])
  · intro e l
    rw [hr]
    apply (hs.read (j+e) (j+l)).congr'
    filter_upwards with n
    simp only [fraction,edge,add_assoc]
  · intro x y
    simpa only [Int.cast_add,add_sub_add_left_eq_sub] using hf (j+x) (j+y)
  simpa only [add_sub_cancel] using And.intro hl ht

end Layered

end Directions.BandGap.Lift.Rank
