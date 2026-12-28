module

public import Directions.Rigidity.Trace27EntropyBasic

/-!
# Sublevel vertices, edges and faces on a square lattice
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff.Lattice

open scoped Classical
variable {n i j : ℕ} {t B R h M : ℝ} {u : ℕ → ℕ → ℝ}


abbrev Node := ℕ × ℕ
abbrev Mesh := ℕ → ℕ → ℝ

def rising (n : ℕ) (u : Mesh) : Prop :=
  ∀ (i j : ℕ), 0 < i → i < n → 0 < j → j < n →
    u i j < u (i-1) j ∨ u i j < u (i+1) j ∨ u i j < u i (j-1) ∨ u i j < u i (j+1)

def rect (p q : ℕ) : Finset Node := range p ×ˢ range q
def level (u : Mesh) (p : Node) := u p.1 p.2
def hor (u : Mesh) (p : Node) := max (level u p) (u (p.1+1) p.2)
def ver (u : Mesh) (p : Node) := max (level u p) (u p.1 (p.2+1))
def quad (u : Mesh) (p : Node) := max (hor u p) (hor u (p.1,p.2+1))

def cell (p q : ℕ) (f : Node → ℝ) (t : ℝ) := (rect p q).filter fun v => f v ≤ t
abbrev nodes (n : ℕ) (u : Mesh) (t : ℝ) := cell (n+1) (n+1) (level u) t
abbrev east (n : ℕ) (u : Mesh) (t : ℝ) := cell n (n+1) (hor u) t
abbrev north (n : ℕ) (u : Mesh) (t : ℝ) := cell (n+1) n (ver u) t
abbrev faces (n : ℕ) (u : Mesh) (t : ℝ) := cell n n (quad u) t

theorem cell_mem {p q : ℕ} {f : Node → ℝ} :
    (i,j) ∈ cell p q f t ↔ i<p ∧ j<q ∧ f (i,j) ≤ t := by
  simp [cell,rect,and_assoc]

theorem east_mem : (i,j) ∈ east n u t ↔
    i < n ∧ j≤n ∧ u i j ≤ t ∧ u (i+1) j ≤ t := by
  simp only [east,cell_mem,hor,level,max_le_iff,Nat.lt_succ_iff]

theorem north_mem : (i,j) ∈ north n u t ↔
    i≤n ∧ j < n ∧ u i j ≤ t ∧ u i (j+1) ≤ t := by
  simp only [north,cell_mem,ver,level,max_le_iff,Nat.lt_succ_iff]

theorem faces_mem : (i,j) ∈ faces n u t ↔
    i < n ∧ j < n ∧ (u i j ≤ t ∧ u (i+1) j ≤ t) ∧
      (u i (j+1) ≤ t ∧ u (i+1) (j+1) ≤ t) := by
  simp only [faces,cell_mem,quad,hor,level,max_le_iff]

theorem nodes_mem : (i,j) ∈ nodes n u t ↔ i≤n ∧ j≤n ∧ u i j ≤ t := by
  simp only [nodes,cell_mem,level,Nat.lt_succ_iff]

end Wolff.Lattice

end Directions
