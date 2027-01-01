/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoTable

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! Split large label tables into independent equalities. -/

def piece {α : Type} (L : List α) (s : α → α → α → ℕ) (R : List α) : List Label :=
  R.map fun x =>
    let v := values L s x
    ((v.map (· ^ 2)).sum,(v.map (· ^ 3)).sum)

theorem piece_append {α : Type} (L : List α) (s : α → α → α → ℕ) (R T : List α) :
    piece L s (R ++ T) = piece L s R ++ piece L s T := by
  simp only [piece,List.map_append]

def rest (L : List V) (G : Guide) (d r s : ℕ) (R : List Label) : Bool :=
  L.all V.good && (G.pairs.isEmpty || scaled L G.pairs) &&
  L.any (fun p => decide (G.x.sdet d p ≠ 0)) &&
  decide (G.x ∈ candidates L R G.tag) &&
  enough L d R G 1 r && enough L d R G (-1) s

theorem supplied {t : Sheet} (R : List Label)
    (he : compute (OrderTypes.sequence t.1) t.1.1 t.2.1.pairs = R)
    (hc : rest (OrderTypes.sequence t.1) t.2.1 t.1.1 t.2.2.1 t.2.2.2 R = true) :
    check t = true := by
  rw [←he] at hc
  exact hc

end Symmetry

end Directions.Critical
