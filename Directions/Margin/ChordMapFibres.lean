module

public import Directions.Margin.ChordMapSeparated

/-!
# Quadratic fibres and the double cover by ordered pairs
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

theorem quadratic_fibre {A B C : ℂ} (ha : A ≠ 0)
    (hp : ∀ z ∈ P, A*z^2+B*z+C=0) : P.card ≤ 2 := by
  rcases P.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  have hi : P ⊆ {x,-B/A-x} := by
    intro y hy
    have he : (y-x) * (A*(y+x)+B) = 0 := by
      linear_combination hp y hy - hp x hx
    rcases mul_eq_zero.mp he with hb|hb
    · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp hb))
    refine mem_insert.mpr (Or.inr (mem_singleton.mpr ?_))
    rw [eq_sub_iff_add_eq,eq_div_iff ha,mul_comm]
    exact eq_neg_of_add_eq_zero_left hb
  exact (card_le_card hi).trans card_le_two

theorem squared_fibre (hx : ∀ x ∈ P, x^2 = a) : P.card ≤ 2 :=
  quadratic_fibre (A:=1) (B:=0) (C:= -a) one_ne_zero (fun x h => by simp [hx x h])

theorem card_coords (hx : ∀ p ∈ s, p.1 ≠ 0) (hy : ∀ p ∈ s, p.2 ≠ 0)
    (he : ∀ p ∈ s, coords p = (a,b)) : s.card ≤ 2 := by
  have ha (p : ℂ × ℂ) (hp : p ∈ s) : p.1/p.2 = a ∧ p.1*p.2 = b :=
    Prod.mk.inj (he p hp)
  have hf : Set.InjOn Prod.fst (↑s : Set (ℂ × ℂ)) := by
    intro p hp q hq ht
    refine Prod.ext ht (mul_left_cancel₀ (hx p hp) ?_)
    rw [(ha p hp).2,ht,(ha q hq).2]
  rw [← card_image_iff.mpr hf]
  apply squared_fibre (a:=a*b)
  intro x hh
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
  rw [← (ha p hp).1,← (ha p hp).2]
  have h := hy p hp
  field_simp

theorem double_cover (hx : ∀ p ∈ s, p.1 ≠ 0) (hy : ∀ p ∈ s, p.2 ≠ 0) :
    s.card ≤ 2 * (s.image coords).card := by
  apply card_le_mul_card_image_of_maps_to (f:=coords)
    (fun p hp => mem_image_of_mem coords hp)
  rintro ⟨a,b⟩ _
  exact card_coords (fun p hp => hx p (mem_filter.mp hp).1)
    (fun p hp => hy p (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2)

end Chord

end Directions
