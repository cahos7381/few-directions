module

public import Directions.NearMinimum.JointSharp

/-!
# Inverse theorems for arbitrary ordered triangles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Spread Observers Dilations
open scoped Classical

variable {P : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {V : ℕ → Finset ℂ}
    {g b h D : ℕ}

/-- The same linear-to-superlinear conclusion holds simultaneously for every
assignment of nonzero signed scales and every dense sampling of directed pairs. -/
theorem normalized_superlinear (g D : ℕ) :
    ∃ N, ∀ P : Finset ℂ, General P → N ≤ P.card → ∀ s : ℂ → ℝ, Valid s P →
      ∀ A ⊆ P ×ˢ P, P.card^2 ≤ g*A.card → D*P.card < (A.image (view s)).card :=
  ⟨Progressions.limit (65536*g^10*D^5)+1,fun _ hp hn _ hs _ ha hm =>
    Progressions.distinct_vectors hp hs ha hm hn⟩

/-- A linear number of distinct rows, positive density of observations and at most
Dn distinct records force many complete observations on a single conic. -/
theorem direction_joint_observations (cfg : Sample P I T V) (hm : I.card*P.card ≤ g*mass I V)
    (hr : P.card ≤ b*I.card) (hk : (observations I T V).card ≤ D*P.card)
    (hn : linearLimit b g D < P.card) :
    ∃ X ⊆ P, OnConic X ∧ I.card*P.card ≤ 8*g^4*D^2*onTrace I T V X := by
  obtain ⟨X,hx,he⟩ := cfg.joint_linear hm hr hk hn
  exact ⟨X,hx.sub,hx.conic,he⟩

/-- Arbitrary distinct ordered triangles suffice if their average stabbing bound
is fixed. They can have the same shape and can share any of their vertices. -/
theorem direction_distinct_stabbing (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hn : max 5 (stabLimit b 2 D h) < P.card)
    (hr : P.card ≤ b*I.card) (hh : 0<h) (hs : Stabbing I T P h) (hd : 2≤D)
    (hk : (lines P).card ≤ D*P.card) :
    ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card+2*(D-1) ∧
      ∀ Y ⊆ P, OnConic Y → 2*D+2 < Y.card → Y ⊆ X := by
  obtain ⟨cfg,hm⟩ := all_observers hp ht hi (max_lt_iff.mp hn).1
  exact cfg.sharp hm hr hs hh (by decide) hd hk (max_lt_iff.mp hn).2

end Directions
