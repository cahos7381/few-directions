module

public import Directions.Conic.SpinRim

/-!
# The four ends are forced if any square is missing
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

open Phase
variable {r w d z₁ z₂ : ℂˣ}

theorem SmallHoles.four (h : SmallHoles A s t) (hm : (missing A).Nonempty) :
    4≤(owners A).card := by
  have hl := (CompleteViews.Rates.circle_missing h.unit hm).2
  have he := missing_card A
  have hc := h.size
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp (show 1<(missing A).card by omega)
  obtain ⟨x,hx,rfl⟩ := exists_square_of_missing ha
  obtain ⟨y,hy,rfl⟩ := exists_square_of_missing hb
  have hx' := mem_owners.mpr ⟨hx,(mem_sdiff.mp ha).2⟩
  have hy' := mem_owners.mpr ⟨hy,(mem_sdiff.mp hb).2⟩
  have hu : ({x,-x,y,-y} : Finset ℂˣ)⊆owners A := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hx',h.twin hx',hy',h.twin hy'⟩
  have hn₁ : x≠y := by rintro rfl;exact hn rfl
  have hn₂ : x≠-y := by rintro rfl;exact hn (neg_mul_neg _ _)
  have hn₃ : -x≠y := by rintro rfl;exact hn (neg_mul_neg _ _).symm
  have hn₄ : -x≠-y := fun hh => hn₁ (neg_injective hh)
  have hcard := card_le_card hu
  simpa [neg_diff x,(neg_diff x).symm,(neg_diff y).symm,hn₁,hn₂,hn₃,hn₄] using hcard

theorem SmallHoles.rims (h : SmallHoles A s t) (hd : t/s*(t/s)≠1)
    (hm : (missing A).Nonempty) : rim A s t ∪ rim A t s=owners A := by
  symm
  apply eq_of_subset_of_card_le (owner_ends hd)
  have hl := (card_union_le ..).trans (Nat.add_le_add (rim_small h) (rim_small h.flip))
  exact hl.trans (h.four hm)

end Turn

end Directions
