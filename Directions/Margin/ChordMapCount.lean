module

public import Directions.Margin.ChordMapOrigin

/-!
# From a uniform pair bound to quadratically many distinct distances
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

def BoundedPairs (P : Finset ℂ) (k : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → (edges P r).card ≤ k

theorem quadratic_count {k : ℕ} (hp : BoundedPairs P k) :
    P.card * (P.card - 1) ≤ k * (lengths P).card := by
  rw [Nat.mul_sub,mul_one,← offDiag_card]
  refine card_le_mul_card_image_of_maps_to (s:=P.offDiag) (t:=lengths P) (f:=fun p : ℂ × ℂ => ‖p.1-p.2‖)
    (fun _ hx => mem_image_of_mem (fun p : ℂ × ℂ => ‖p.1-p.2‖) hx) _ ?_
  intro r hr
  obtain ⟨x,_,y,_,hxy,rfl⟩ := mem_lengths.mp hr
  exact hp _ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))

def edgeBound := 2 * 2 * (2 * Biquad.torusBound) + 8

theorem bounded_layers {G : Finset ℂ} (hF : ¬round F) (hh : 0 < h)
    (hu : ∀ u ∈ G, ‖u‖ = 1) (hg : G.card ≤ 2) (hs : P ⊆ insert 0 (G * roots h)) :
    BoundedPairs (P.image F) edgeBound := by
  intro r hr
  exact (layer_multiplicity hF hr hh hu hs).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul hg hg)) _)

end Chord

end Directions
