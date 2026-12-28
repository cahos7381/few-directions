module

public import Directions.Margin.ChordMapReduction

/-!
# A dichotomy for the Euclidean distance set of a low-direction configuration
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

open Turn Turn.Petals Jet RimSpectrum
variable {η : ℝ} {N k : ℕ}

theorem Form.alternatives (hf : Form P m) (F : PlaneMap) :
    Alternatives (P.image F) m edgeBound := by
  by_cases hr : round F
  · by_cases hz : 0 ∈ P
    · right; left
      exact ⟨centre_map hr hz (fun _ => hf.unit), by rw [lengths_map hr,hf.number,ite_eq_left hz]⟩
    left
    refine ⟨circle_map hr (fun x hx => hf.unit hx (fun he => hz (he ▸ hx))),?_⟩
    rw [lengths_map hr,hf.number,ite_eq_right hz,add_zero]
  right; right
  obtain ⟨G,h,hh,hu,hg,hs⟩ := hf.layers
  have hb := bounded_layers hr hh hu hg hs
  exact ⟨thin_map hr (fun _ => hf.unit),hb,quadratic_count hb⟩

theorem alternatives_of_form (hf : Form (P.image F) m) :
    Alternatives P m edgeBound := by
  have h := hf.alternatives F.symm
  rwa [image_affine_symm] at h

theorem uniform_distances :
    ∃ η : ℝ, 0 < η ∧ ∃ N k : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      ((lines P).card : ℝ) ≤ (3/2+η)*P.card → Alternatives P (lines P).card k := by
  obtain ⟨η,hη,_,N,_,hf⟩ := uniform_form
  refine ⟨η,hη,N,edgeBound,?_⟩
  intro P hg hn hm
  obtain ⟨F,h⟩ := hf P hg hn hm
  exact alternatives_of_form h

theorem count_large (hk : k < P.card) (hn : 2 ≤ P.card)
    (hp : P.card * (P.card - 1) ≤ k * (lengths P).card) :
    P.card ≤ (lengths P).card := by
  by_contra! hs
  have hq := Nat.mul_lt_mul_of_pos_right hk (show 0 < P.card - 1 by omega)
  have ht := Nat.mul_le_mul_left k (show (lengths P).card ≤ P.card - 1 by omega)
  omega

end Chord

end Directions
