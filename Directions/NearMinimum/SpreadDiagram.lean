module

public import Directions.NearMinimum.SpreadSeparate
public import Directions.NearMinimum.RichOrdinary

/-!
# Ordered triangles and arbitrary observers in general position
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}


structure Tri where
  a : ℂ
  b : ℂ
  c : ℂ

namespace Tri
def pts (d : Tri) : Finset ℂ := {d.a,d.b,d.c}

def shape (d : Tri) := triangle d.a d.b d.c

def slopes (d : Tri) (p : ℂ) : Pattern := (slope p d.a,slope p d.b,slope p d.c)

def seen (d : Tri) (p : ℂ) := eye (slope p d.a) (slope p d.b) (slope p d.c)

def reads (D : Finset ℝ) (d : Tri) (p : ℂ) : Key :=
  (rank D (slope p d.a),rank D (slope p d.b),rank D (slope p d.c))

def Proper (d : Tri) (P : Finset ℂ) : Prop :=
    d.a ∈ P ∧ d.b ∈ P ∧ d.c ∈ P ∧ d.a ≠ d.b ∧ d.a ≠ d.c ∧ d.b ≠ d.c

theorem mem {d : Tri} (hd : d.Proper P) : d.pts ⊆ P := by
  intro x hx
  simp only [pts,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact hd.1
  · exact hd.2.1
  exact hd.2.2.1

theorem outside {d : Tri} (h : p ∉ d.pts) : p ≠ d.a ∧ p ≠ d.b ∧ p ≠ d.c := by
  simpa [pts] using h

theorem card {d : Tri} (hd : d.Proper P) : d.pts.card = 3 := by
  simp [pts,hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2]

end Tri

/-- The row family may overlap in one vertex. The observers form an arbitrary
subset of the ambient configuration. -/
structure Diagram (P : Finset ℂ) (I : Finset ℕ) where
  g : General P
  sep : Set.InjOn re ↑P
  d : ℕ → Tri
  valid : ∀ i ∈ I, (d i).Proper P
  many : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 5 ≤ ((d i).pts ∪ (d j).pts).card
  diff : Set.InjOn (fun i => (d i).shape) ↑I

namespace Diagram
variable (a : Diagram P I)
include a

theorem different (hp : p ∈ P) (hx : x ∈ P) (hy : y ∈ P)
    (h₁ : p ≠ x) (h₂ : p ≠ y) (h₃ : x ≠ y) : slope p x ≠ slope p y := by
  intro he
  apply a.g.turn_ne hp hx hy h₁ h₂ h₃
  rw [turn_ratio (fun h => h₁ (a.sep hp hx h)) (fun h => h₂ (a.sep hp hy h)), he]
  ring

theorem good (hi : i ∈ I) (hp : p ∈ P) (ho : p ∉ (a.d i).pts) :
    Agrees (a.d i).shape (slope p (a.d i).a) (slope p (a.d i).b) (slope p (a.d i).c) := by
  obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := a.valid i hi
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside ho
  exact agrees (fun h => hab (a.sep ha hb h)) (fun h => h₁ (a.sep hp ha h))
    (fun h => h₂ (a.sep hp hb h)) (fun h => h₃ (a.sep hp hc h)) rfl rfl rfl
    (a.different hp ha hb h₁ h₂ hab) (a.different hp ha hc h₁ h₃ hac)
      (a.different hp hb hc h₂ h₃ hbc)

theorem unique (hi : i ∈ I) (hx : x ∈ P) (hy : y ∈ P)
    (h₁ : x ∉ (a.d i).pts) (h₂ : y ∉ (a.d i).pts)
    (he : ((a.d i).seen x).re = ((a.d i).seen y).re) : x = y := by
  by_contra h
  apply a.different (a.valid i hi).2.2.1 hx hy (Tri.outside h₁).2.2.symm
    (Tri.outside h₂).2.2.symm h
  rw [slope_symm, slope_symm _ y]
  exact he

end Diagram

end Spread

end Views

end Directions
