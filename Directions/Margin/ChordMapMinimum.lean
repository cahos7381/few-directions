module

public import Directions.Margin.ChordMapDeletion

/-!
# Minimum distance count, including all equality cases near the direction threshold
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

theorem euclidean_minimum (hf : Form (P.image F) m) (hn : 2000 ≤ P.card)
    (hk : edgeBound < P.card) :
    P.card/2 ≤ (lengths P).card ∧ ((lengths P).card = P.card/2 ↔ Extremal P) := by
  have ht := hf.lower
  rw [card_image_of_injective _ F.injective] at ht
  have h := euclidean_lower hf (by omega) hk
  have hl : P.card/2 ≤ (lengths P).card := by omega
  refine ⟨hl,?_,fun he => (he.upper hn).antisymm hl⟩
  intro hd
  have hr := similarity_of_few_lengths hf (by omega) hk (by omega)
  have hs := hf.small (by rw [card_image_of_injective _ F.injective]; omega)
  obtain ⟨a,b,ha,he⟩ := round_in_polygon hr (by omega) hs
  rw [image_affine_symm] at he
  exact extremal_of_polygon ha he (by omega)

theorem uniform_minimum :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card →
      P.card/2 ≤ (lengths P).card ∧ ((lengths P).card = P.card/2 ↔ Extremal P) := by
  obtain ⟨η,hη,_,N,hn,hf⟩ := uniform_form
  refine ⟨η,hη,max N (edgeBound+1),?_⟩
  intro P hg hp hm
  obtain ⟨hp,hw⟩ := max_le_iff.mp hp
  obtain ⟨F,h⟩ := hf P hg hp hm
  exact euclidean_minimum h (hn.trans hp) hw

theorem half_minimum :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card ≤ 3*P.card →
      P.card/2 ≤ (lengths P).card ∧ ((lengths P).card = P.card/2 ↔
        (∃ a b : ℂ, a ≠ 0 ∧ P = polygon a b P.card) ∨
        (Even P.card ∧ ∃ a b : ℂ, a ≠ 0 ∧ ∃ x ∈ polygon a b (P.card+1),
          P = (polygon a b (P.card+1)).erase x)) := by
  obtain ⟨η,hη,N,h⟩ := uniform_minimum
  exact ⟨N,fun P hg hn hm => h P hg hn (RimSpectrum.covers_low hη hm)⟩

end Chord

end Directions
