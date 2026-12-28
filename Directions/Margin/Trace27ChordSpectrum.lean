module

public import Directions.Margin.Trace27ChordRadius
public import Directions.Margin.Trace27ChordThick

/-!
# Distance counts in circular normal form

The density assumptions here agree with those used in the first
failure spectrum. The quotient calculation also applies more generally.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical Pointwise ComplexConjugate

namespace Directions.Chord

open Turn Turn.Petals

variable {P : Finset ℂ} {h m : ℕ} {g : ℂ}

/-- A dense subset of one regular polygon realizes every chord length. -/
theorem lengths_roots (hs : P ⊆ roots m) (hm : 5*m ≤ 8*P.card) (hn : 2000 ≤ P.card) :
    (lengths P).card = m/2 := by
  have hp : 0 < m := by
    by_contra! he
    have hz : m = 0 := by omega
    have ht := card_le_card hs
    have hz₀ : (roots 0).card = 0 := by simp [roots]
    rw [hz,hz₀] at ht
    omega
  have hd : Shapes.Distinct ((1:ℂ)^m) 1 := by intro j hj hj'; omega
  have ht := hs.trans (layers_roots (g:=(1:ℂ)) (k:=1) (by decide))
  have he := lengths_dense_layers hp (by decide : 0<1) (norm_one : ‖(1:ℂ)‖ = 1)
    hd (by decide) ht (by omega)
  simpa using he

/-- Two sufficiently dense circular layers, with quotient order at least four. -/
theorem lengths_layers (hs : P ⊆ layers g h 2) (hg : ‖g‖ = 1)
    (hd : Shapes.Distinct (g^h) 4) (hm : 5*(3*h) ≤ 8*P.card)
    (_hn : 2000 ≤ P.card) (hh : 0 < h) :
    (lengths P).card = 3*h/2 :=
  lengths_dense_layers hh (by decide : 0<2) hg hd (by decide) hs (by omega)

private theorem rim_inside (h : ℕ) : rim h ⊆ layers I h 2 := by
  intro z hz
  rcases mem_union.mp hz with hk|hk
  · exact layers_roots (by decide : 0<2) hk
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
  exact mem_layers.mpr ⟨1,by decide,u,hu,by simp⟩

private theorem quarter_distinct (ho : Odd h) : Shapes.Distinct (I^h) 4 := by
  intro j hj hj'
  rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl
  · rw [pow_one]
    exact rot_ne_one ho
  · rw [rot_sq ho]
    norm_num
  rw [pow_succ,rot_sq ho,neg_one_mul]
  exact fun he => rot_ne_neg_one ho (neg_eq_iff_eq_neg.mp he)

/-- The radius contributes one more length and cannot coincide with a rim chord. -/
theorem lengths_model (ho : Odd h) (h₀ : 0 ∈ P) (hs : P ⊆ model h)
    (hm : 5*(3*h) ≤ 8*P.card) (hn : 2000 ≤ P.card) :
    (lengths P).card = 3*h/2 + 1 := by
  have hh : 0 < h := by obtain ⟨j,hj⟩ := ho; omega
  have hP : P.erase 0 ⊆ rim h := by
    intro z hz
    obtain ⟨hz₀,hz⟩ := mem_erase.mp hz
    exact (mem_insert.mp (hs hz)).resolve_left hz₀
  have hc := card_erase_of_mem h₀
  have ht := lengths_dense_layers hh (by decide : 0<2) norm_I (quarter_distinct ho)
    (by decide) (hP.trans (rim_inside h)) (by omega)
  have he := lengths_center_rim hh ho hP (card_pos.mp (by omega))
  rw [insert_erase h₀,ht] at he
  exact he

end Directions.Chord
