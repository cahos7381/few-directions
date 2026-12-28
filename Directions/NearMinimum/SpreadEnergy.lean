module

public import Directions.NearMinimum.SpreadLayers

/-!
# From many observations to a lower bound on the number of different slope triples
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

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

theorem Diagram.sweep (a : Diagram P I) (ha : a.Clean U) (ho : O ⊆ P)
    (hsub : ∀ i ∈ I, U i ⊆ O) (ht : a.Thin U q) (hq : 1 ≤ q)
    (hv : ∀ i ∈ I, U i ⊆ V i) (sz : Rich.Estimate s α β c)
    (hs : Rich.Scale s α β c O.card q I.card H J) :
    ∃ w : ℕ, H^2*(∑ i ∈ I, (U i).card) ≤ H^2*w + 290*q*I.card^2 ∧
      w^2 ≤ (a.spectrum V).card*(I.card*O.card + 3200002*J*I.card^2) := by
  obtain ⟨d,rfl⟩ := a.exists_chart
  obtain ⟨b,hb⟩ := d.make_table ha (fun i hi => card_le_card (hsub i hi)) hq ht
  have he := d.energy b hb ha ho hsub sz hs
  have hl := b.removal hs.pos hs.cap
  rw [sum_congr rfl (fun _ hi => d.row_size ha hi)] at hl
  refine ⟨_,hl,?_⟩
  apply (b.box_bound H (D := I.biUnion (d.row U))
    (fun i hi => subset_biUnion_of_mem _ hi)).trans
  exact Nat.mul_le_mul (d.palette hv) (Nat.add_le_add_left he _)

end Spread

end Views

end Directions
