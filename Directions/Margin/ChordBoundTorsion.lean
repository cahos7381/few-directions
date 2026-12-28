module

public import Directions.Margin.ChordBoundLaw

/-!
# The cost of an arbitrary family of torsion rotations is that of just one polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Universal

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

theorem along_bound_le (h : ℕ) : alongBound h ≤ 72 := by
  unfold alongBound
  split_ifs <;> decide

theorem torsion_layers (hF : ¬round F) (hh : 0 < h)
    (hm : 0 < m) (ht : ∀ a ∈ G, a^m = 1) (hs : P ⊆ G * roots h) :
    BoundedPairs (P.image F) (alongBound (m*h)) := by
  apply roots_along_bound hF (Nat.mul_pos hm hh)
  intro x hx
  obtain ⟨a,ha,y,hy,rfl⟩ := mem_mul.mp (hs hx)
  rw [mem_roots (Nat.mul_pos hm hh), mul_pow, pow_mul, ht a ha, one_pow, one_mul,
    mul_comm, pow_mul, (mem_roots hh).mp hy, one_pow]

theorem torsion_multiplicity (hF : ¬round F) (hh : 0 < h)
    (hm : 0 < m) (ht : g^m = 1)
    (hs : P ⊆ Turn.Petals.layers g h 2) :
    BoundedPairs (P.image F) 72 := by
  have hv : ∀ a ∈ ({1,g} : Finset ℂ), a^m = 1 := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact one_pow _
    exact ht
  exact (torsion_layers hF hh hm hv (hs.trans (two_layers_sub g h))).increase (along_bound_le _)

theorem polygon_bound (hF : ¬round F) (hh : 0 < h) (hs : P ⊆ roots h) :
    BoundedPairs (P.image F) 72 ∧
    P.card * (P.card-1) ≤ 72 * (lengths (P.image F)).card := by
  have hp := (roots_along_bound hF hh hs).increase (along_bound_le _)
  have hc := quadratic_count hp
  rw [card_image_of_injective _ F.injective] at hc
  exact ⟨hp,hc⟩

end Chord.Universal

end Directions
