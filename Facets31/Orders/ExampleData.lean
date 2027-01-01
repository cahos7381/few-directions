/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Orders.ExampleTemplate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Examples
open Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

open GrowthTypes

def factors (q : Fin d → ℂ) : Finset ℂ := univ.image q

theorem factor_at (q : Fin d → ℂ) (i : Fin d) : q i ∈ factors q :=
  mem_image_of_mem q (mem_univ _)

theorem factors_card (hq : AlgebraicIndependent ℚ q) : (factors q).card = d := by
  rw [factors,card_image_of_injective _ hq.injective,card_univ,Fintype.card_fin]

theorem factors_two (hq : AlgebraicIndependent ℚ q) : 2 ∉ factors q := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  apply hq.transcendental i
  rw [hi]
  exact_mod_cast (isAlgebraic_natCast (R:=ℚ) (A:=ℂ) 2)

theorem factors_real (hi : ∀ i, (q i).im = 0) : ∀ u ∈ factors q, u.im = 0 := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact hi i

theorem factors_pos (hp : ∀ i, 0 < (q i).re) : ∀ u ∈ factors q, 0 < u.re := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact hp i

theorem tied (hu : u = 1 ∨ u ∈ factors q) : Tied q u := by
  rcases hu with rfl|hu
  · exact ⟨1,by decide,fun _ => 0,by simp⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  refine ⟨1,by decide,fun j => if j=i then 1 else 0,?_⟩
  rw [pow_one,prod_eq_single i]
  · simp
  · intro j _ hij; simp [hij]
  · simp

theorem data (hq : AlgebraicIndependent ℚ q) (hu : factors q ⊆ U)
    (hv : U ⊆ insert 2 (factors q)) (hm : 0 < m) : Data (template U m) (row 0) q := by
  refine ⟨mem_row U hm,hq,fun i => realizes (hu (factor_at q i)) m,?_⟩
  intro z hz
  rcases ratios U m z hz with h | h
  · rw [h]; exact isAlgebraic_one
  rcases mem_insert.mp (hv h) with h | h
  · rw [h]
    exact_mod_cast (isAlgebraic_natCast
      (R:=IntermediateField.adjoin ℚ (Set.range q)) (A:=ℂ) 2)
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  rw [←hi]
  exact isAlgebraic_algebraMap (⟨q i,IntermediateField.subset_adjoin ℚ _
    (Set.mem_range_self i)⟩ : IntermediateField.adjoin ℚ (Set.range q))

theorem mixed_data (hq : AlgebraicIndependent ℚ q) (hm : 0 < m)
    (ht : Admissible (template (insert 2 (factors q)) m)) :
    Law (template (insert 2 (factors q)) m) (d+1) false := by
  let T := template (insert 2 (factors q)) m
  have hd : Data T (row 0) q :=
    data hq (subset_insert _ _) (Subset.refl _) hm
  obtain ⟨z,hz,he⟩ := realizes (mem_insert_self (2:ℂ) (factors q)) m
  have hu : 2 ∈ heightGroup T := he ▸ ratio_mem_heightGroup hd.anchor hz
  have ha : IsAlgebraic ℚ (2:ℂ) := by exact_mod_cast isAlgebraic_natCast (R:=ℚ) (A:=ℂ) 2
  have hi : Infinite (2:ℂ) := expanding (by norm_num)
  exact hd.mixed_law ht (mixed_rank_lower ht.external ht.triangle q hq hd.member hu hi ha)

end Examples

end ComplexGap


end Directions.Critical
