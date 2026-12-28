module

public import Directions.Margin.ChordFourPartition

/-!
# A joint bound for quotient and product coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Four

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

open Universal hiding frequency frequency_bounds FrequencyLaw frequency_principal principal_frequency_law conic_frequency_law uniform_frequency_law


theorem four_coords (hF : ¬round F) (hr : 0 < r)
    (hh : 0 < h) (hg : ‖g‖ = 1) (ht : g^(8*h) ≠ 1) (hs : P ⊆ layers g h 2)
    (hp : s ⊆ P ×ˢ P) (hl : ∀ p ∈ s, ‖F p.1 - F p.2‖ = r) :
    (s.image coords).card ≤ 132 := by
  let D := s.image coords
  let A := classOf D h 1 1
  let B := classOf D h 1 (g^2)
  let C := classOf D h g g
  let E := classOf D h (g⁻¹) g
  have hcov : D ⊆ A ∪ B ∪ C ∪ E := cover hh hg hs hp
  have hsub : A ∪ B ∪ C ∪ E ⊆ D :=
    union_subset (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (filter_subset _ _)) (filter_subset _ _)
  have hc : D.card ≤ A.card+B.card+C.card+E.card :=
    (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have ht1 := tilt_ne hF
  have ht2 : conj (tilt F) ≠ 0 := by simpa
  refine hc.trans (jamison_four_torus (e:=mean F) hh hg ht (neg_ne_zero.mpr ht1)
    (neg_ne_zero.mpr ht2) (by positivity : (↑(r^2) : ℂ) ≠ 0) ?_ ?_ ?_ ?_ ?_)
  · intro p h
    simpa using (mem_filter.mp h).2
  · intro p h
    simpa using (mem_filter.mp h).2
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ h => (mem_filter.mp h).2
  intro p h
  obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp (hsub h)
  obtain ⟨hx,hy⟩ := mem_product.mp (hp he)
  have hu := layers_unit hh hg _ (hs hx)
  have hv := layers_unit hh hg _ (hs hy)
  simpa using eq_coords F (a:=1) (b:=1) (r:=r) norm_one norm_one hu hv
    (by simpa using hl (x,y) he)

end Chord.Four

end Directions
