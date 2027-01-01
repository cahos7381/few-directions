/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricStable

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
variable {L : Finset ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}


open Fibres Levels
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {k r : ℕ} {v : Fin r → ℂ} {κ a : ℝ}

open IntermediateField Label.General
variable {τ ζ x : ℂ}

theorem lifted_moves (h : Base T p z) (hc : Coordinates (ratios T p) q f B)
    (hv : ∀ i, v i∈samples T p z) (hz : IsPrimitiveRoot ζ f) :
    ∃ C : ℕ, ∀ A : Finset ℂ, 2≤A.card → ∀ i, Step A (C*excess A T) (lifted v f ζ i) := by
  have hh (i : Fin (r*f.totient)) :
      ∃ M : ℕ, ∀ A : Finset ℂ, 2≤A.card → Step A (M*excess A T) (lifted v f ζ i) := by
    let j : Fin r × Fin f.totient := finProdFinEquiv.symm i
    have hm := generated_height h.first (hc.roots ζ hz.pow_eq_one)
    obtain ⟨M,hM⟩ := MixedRank.action h.ext ((heightGroup T).pow_mem hm j.2.val)
    refine ⟨4+2*M,fun A ha => ?_⟩
    have hs := (h.samples_move ha).2 _ (hv j.1)
    exact ((hM A ha).scale hs).mono (by apply le_of_eq;ring)
  choose m hm using hh
  refine ⟨∑ i, m i,fun A ha i => ?_⟩
  have he : m i ≤ ∑ j, m j := single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (hm i A ha).mono (Nat.mul_le_mul_right _ he)

theorem target (h : Base T p z) (ha : 2≤A.card) :
    (Inactive.images A T p).card ≤ A.card + excess A T := by
  apply le_trans (b:=((directions (scene A T)).erase none).card)
  · apply card_le_card_of_injOn (label p) _ (label_injective (h.ext _ h.first)).injOn
    intro x hx
    obtain ⟨g,hg,hh⟩ := mem_biUnion.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
    exact transversal_mem (h.ext _ h.first) hw (h.ext _ hw) ht
  rw [card_erase_of_mem (horizontal_mem T ha),excess]
  omega

theorem coordinates_moves (h : Base T p z) (hc : Coordinates (ratios T p) q f B) :
    ∃ M : ℕ, ∀ A : Finset ℂ, 2≤A.card → ∀ i, Action A (M*excess A T) (q i) := by
  obtain ⟨M,_,hm⟩ := MixedRank.uniform h.ext (fun i => generated_height h.first (hc.free i))
    ((heightGroup T).one_mem)
  exact ⟨M,fun A ha => (hm A ha).1⟩


end Toric

end ComplexGap

end Directions.Critical
