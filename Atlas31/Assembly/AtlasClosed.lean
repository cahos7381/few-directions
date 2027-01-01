/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Models.AtlasVector
public import Critical31.Mixed.MixedLabels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

abbrev Spec := ℕ × List (List V)
abbrev Chart := ℕ → ℕ → ℂ

def model (q : Spec) := points q.1 q.2

def Listed (A : List Spec) (P : Finset ℂ) : Prop :=
  ∃ q ∈ A, ∃ F : PlaneMap, P.image F = model q

def strip (m : List ℕ) (w : Chart) :=
  (List.range m.length).map fun i => (List.range (n m i)).map (w i)

def shape (m : List ℕ) (w : Chart) := doubled (strip m w).flatten.toFinset

def circleLabels (m : List ℕ) (w : Chart) : List ℂ :=
  (w 0 0 :: mixedLabels m w) ++
  (List.range (n m (m.length-1))).flatMap fun a =>
    (List.range (n m 0)).map fun b => w (m.length-1) a - w 0 b

/-- Conditions on one whole half-turn of a symmetric critical fan disjoint
from the case of three rows parallel to the first ray. -/
structure Complete (m : List ℕ) (w : Chart) : Prop where
  full : MixedWindow m w true
  bound : m.sum ≤ 24
  many : 3 ≤ m.length
  diff : ∀ i a j b, i < j → j < m.length → a < n m i → b < n m j →
    ∃ u ∈ circleLabels m w, det (w i a-w j b) u = 0
  off : ¬(∀ i a, 0 < i → i < m.length → a < n m i → (w i a).im=1)
  wrap : ∀ a b, a+1 < n m (m.length-1) → b+1 < n m 0 →
    det (w (m.length-1) (a+1)-w 0 (b+1)) (w (m.length-1) a-w 0 b) = 0

theorem Complete.window {m : List ℕ} {w : Chart} (H : Complete m w) : MixedWindow m w false :=
  H.full.prefix ⟨H.full.two,le_rfl,H.full.pos,fun _ _ => le_rfl,fun _ _ _ => rfl⟩

end Atlas

end Directions.Critical
