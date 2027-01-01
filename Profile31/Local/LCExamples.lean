/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCTests

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Reductions to a single extremal principle. -/

open Real Fibres

variable {q : ℂ}

theorem two_maps (hq : q≠0) {A : Finset ℂ} (ha : 2≤A.card) :
    let e := excess A (triangle q)
    Step A e 1 ∧ Action A e q := by
  have ht : ∀ z ∈ triangle q, z.2 ≠ 0 := by
    intro z hz
    simp only [triangle,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> simp [apex,hq]
  have h (z : Point) := transversal_near (z:=z) ha ht (p:=(0,1)) (by simp [triangle])
  constructor
  · have hs := h (z:=(-1,1)) (by simp [triangle])
    rw [show act (chart (0,1) (-1,1)) = (fun x => x+1) by funext x;simp [act,chart]] at hs
    exact hs
  have hd := h (z:=apex q) (by simp [triangle])
  rw [show act (chart (0,1) (apex q)) = (fun x => q*x+0) by funext x;simp [act,chart,apex]] at hd
  exact ⟨0,hq,hd⟩

theorem triangle_test (hq : q≠0)
    (h : ∀ A : Finset ℂ, 0∈A → excess A (triangle q) ≤ 1 + mismatch q A) :
    Test q (fun A => excess A (triangle q)) := by
  refine ⟨fun A ha => ?_,fun A h₀ _ => h A h₀⟩
  obtain ⟨hh,hd⟩ := two_maps hq ha
  exact ⟨hd,1,one_ne_zero,hh.mono (by omega)⟩

theorem upper_of_expanding (hq : 1<‖q‖) (hi : IsAlgebraic ℚ q) : Upper q := by
  intro ε hε
  have h := mismatch_upper_mahler hq (Height.primitive_nonzero q) (Height.primitive_root hi) hε
  simpa only [measure_identity,mismatch,add_assoc] using h

theorem triangle_expanding (hq : 1<‖q‖) (hi : IsAlgebraic ℚ q) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastExcess (triangle q) k (mark k):ℝ)*log k/k)
      atTop (nhds (log (weightedMass q))) := by
  apply (triangle_test (nonzero hq) ?_).profile (nonzero hq) hi (upper_of_expanding hq hi) mark
  exact fun _ h₀ => by simpa only [mismatch,add_assoc] using triangle_price hq h₀

end LocalSize

end ComplexGap

end Directions.Critical
