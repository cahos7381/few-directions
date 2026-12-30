module

public import Lift30.Flows.Macro

/-! # From a macroscopic support relation to a quadratic clock

Only nonempty fibers, a bound on the marks, and the pair identity on the
support are used. In particular the support need not be a priori a graph.
-/

@[expose] public section

namespace Lift30

/-- Conditions on the macroscopic support. The support relation
R x v a b records position, velocity, velocity mark and position mark. -/
structure MacroSupport (R : ℝ → ℝ → ℝ → ℝ → Prop) (S : Set ℝ) (F : ℝ → ℝ) : Prop where
  speed : ∀ v ∈ S, |v| ≤ 1
  full : ∀ x v, |x| < 5 → v ∈ S → ∃ a b, R x v a b
  bounded : ∃ M : ℝ, ∀ x v a b, |x| < 5 → v ∈ S → R x v a b → |a| ≤ M ∧ |b| ≤ M
  secant : ∀ x y v w a b a' b', |x| < 5 → |y| < 5 → v ∈ S → w ∈ S → v ≠ w →
    R x v a b → R y w a' b' → |(x-y)/(v-w)| < 3/2 →
    b - b' - (x-y)/(v-w)*(a-a') = (v-w)*F ((x-y)/(v-w))

namespace MacroSupport

variable {R : ℝ → ℝ → ℝ → ℝ → Prop} {S : Set ℝ} {F : ℝ → ℝ}
variable (H : MacroSupport R S F)
variable {v w z x y a b a' b' t : ℝ}

include H

theorem secant_at (hx : |x| < 5) (hy : |y| < 5)
    (hv : v ∈ S) (hw : w ∈ S) (hne : v ≠ w)
    (h₁ : R x v a b) (h₂ : R y w a' b')
    (ht : |t| < 3/2) (he : x-y = t*(v-w)) :
    b - b' - t*(a-a') = (v-w)*F t := by
  have hdiv : (x-y)/(v-w) = t := (div_eq_iff (sub_ne_zero.mpr hne)).mpr he
  have e := H.secant x y v w a b a' b' hx hy hv hw hne h₁ h₂ (by rwa [hdiv])
  rwa [hdiv] at e

theorem pick :
    ∃ A B : ℝ → ℝ → ℝ, MacroBox S A B F ∧
      ∀ x v, |x| ≤ 4 → v ∈ S → R x v (A x v) (B x v) := by
  classical
  have h : ∀ x v, ∃ a b, |x| ≤ 4 → v ∈ S → R x v a b := by
    intro x v
    by_cases he : |x| ≤ 4 ∧ v ∈ S
    · obtain ⟨a,b,h₀⟩ := H.full x v (by linarith [he.1]) he.2
      exact ⟨a,b,fun _ _ => h₀⟩
    · exact ⟨0,0,fun hx hv => (he ⟨hx,hv⟩).elim⟩
  choose A B hAB using h
  refine ⟨A,B,⟨H.speed,?_,?_⟩,hAB⟩
  · obtain ⟨M,hM⟩ := H.bounded
    exact ⟨M,fun x v hx hv => hM x v _ _ (by linarith) hv (hAB x v hx hv)⟩
  · intro x y v w t hx hy hv hw hne ht he
    exact H.secant_at (by linarith) (by linarith) hv hw hne
      (hAB x v hx hv) (hAB y w hy hw) ht he

/-- On the smaller closed interval each fiber is automatically a singleton.
This is not needed to deduce the quadratic form of the clock. -/
theorem unique (hx : |x| ≤ 4) (hv : v ∈ S) (hw : w ∈ S) (hne : v ≠ w)
    (h₁ : R x v a b) (h₂ : R x v a' b') : a = a' ∧ b = b' := by
  have hx' : |x| < 5 := by linarith
  obtain ⟨c,d,hcd⟩ := H.full x w hx' hw
  have hs : |v-w| ≤ 2 := by linarith only [abs_sub v w, H.speed v hv, H.speed w hw]
  have hy : |x-(1/4)*(v-w)| < 5 := by
    have h₀ := abs_sub x ((1/4)*(v-w))
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at h₀
    linarith only [h₀,hx,hs]
  obtain ⟨e,f,hef⟩ := H.full _ w hy hw
  have ht : |(1:ℝ)/4| < 3/2 := by norm_num
  have hz : |(0:ℝ)| < 3/2 := by norm_num
  have h₀ := H.secant_at hx' hx' hv hw hne h₁ hcd hz (by ring)
  have h₀' := H.secant_at hx' hx' hv hw hne h₂ hcd hz (by ring)
  have h₃ := H.secant_at hx' hy hv hw hne h₁ hef ht (by ring)
  have h₃' := H.secant_at hx' hy hv hw hne h₂ hef ht (by ring)
  constructor <;> linarith only [h₀,h₀',h₃,h₃']

theorem quadratic (hv : v ∈ S) (hw : w ∈ S) (hz : z ∈ S)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) :
    ∃ a b c : ℝ, ∀ t, |t| < 3/2 → F t = a + b*t + c*t^2 := by
  obtain ⟨A,B,h,_⟩ := H.pick
  exact h.quadratic hv hw hz hvw hvz hwz

end MacroSupport

end Lift30
