module

public import Addenda.Angles.ChordUniformPentagon

/-!
# Fixed-radius neighbours on a noncircular ellipse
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


def neighbours (P : Finset ℂ) (v : ℂ) (r : ℝ) := P.filter (fun z => ‖z-v‖ = r)
def pinnedLengths (P : Finset ℂ) (v : ℂ) := (P.erase v).image (fun z => ‖z-v‖)

theorem image_neighbours (F : PlaneMap) (P : Finset ℂ) (v : ℂ) (r : ℝ) :
    neighbours (P.image F) v r = (P.filter (fun z => ‖F z-v‖ = r)).image F := by
  unfold neighbours
  exact filter_image ..

theorem ellipse_neighbours (hF : ¬round F) (hu : ∀ x ∈ P, ‖x‖ = 1) (v : ℂ) (r : ℝ) :
    (neighbours (P.image F) v r).card ≤ 4 := by
  rw [image_neighbours,card_image_of_injective _ F.injective]
  exact circle_four hF (fun x hx => hu x (mem_filter.mp hx).1)
    (fun _ hx => (mem_filter.mp hx).2)

theorem regular_neighbours (hf : Jet.fits P) (hn : 1 ≤ P.card) (ho : ¬ OnRound P)
    (v : ℂ) (r : ℝ) : (neighbours P v r).card ≤ 4 := by
  obtain ⟨F,hF⟩ := hf
  have ht := card_le_card hF
  rw [card_image_of_injective _ F.injective,roots_size] at ht
  have hp : 0 < (lines P).card := hn.trans ht
  have hr : ¬round F.symm := by
    intro hr
    have h := circle_map hr (fun _ hx => roots_unit hp (hF hx))
    exact ho (by rwa [image_affine_symm] at h)
  have hb := ellipse_neighbours hr (fun _ hx => roots_unit hp (hF hx)) v r
  rwa [image_affine_symm] at hb

theorem pinned_lower {k : ℕ} (hh : ∀ r, (neighbours P v r).card ≤ k) :
    (P.erase v).card ≤ k * (pinnedLengths P v).card := by
  have hs : P.erase v ⊆ (pinnedLengths P v).biUnion (neighbours P v) := by
    intro x hx
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hx,mem_filter.mpr ⟨(mem_erase.mp hx).2,rfl⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _r ∈ pinnedLengths P v, k := sum_le_sum (fun r _ => hh r)
    _ = _ := by simp [mul_comm]

theorem strict_pinned :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → ¬OnRound P →
      ∀ v : ℂ, (∀ r, (neighbours P v r).card ≤ 4) ∧
      (P.erase v).card ≤ 4*(pinnedLengths P v).card := by
  obtain ⟨N,h⟩ := jamison_sharp_rigidity
  refine ⟨max 1 N,?_⟩
  intro P hg hn hm hr v
  have he := regular_neighbours (h P hg (by omega) hm) (by omega) hr v
  exact ⟨he,pinned_lower he⟩

end Chord

end Directions
