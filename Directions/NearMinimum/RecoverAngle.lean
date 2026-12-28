module

public import Directions.NearMinimum.OpenConics

/-!
# Restoring the contact angle with one spare direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hidden

open Chord

variable {P A B : Finset ℂ} {p t u z x : ℂ} {h : ℕ}

/-- The polygon after restoring one point, on the side of pole p only. -/
structure Restored (P B : Finset ℂ) (p : ℂ) (h : ℕ) : Prop where
  pos : 0 < h
  even : Even h
  poly : OneLayer B h
  hp : p ∈ P
  hn : -p ∈ P
  nz : p ≠ 0
  off : ‖p‖ ≠ 1
  cover : ∀ y ∈ B, y ∈ P ∨ -y ∈ P
  general : General P
  simple : General (insert p B)
  included : codes (insert p B) ⊆ codes P
  size : (codes P).card + 1 ≤ 2*B.card

namespace Restored

theorem avoid (a : Restored P B p h) : p ∉ B :=
  fun h => a.off (roots_unit a.pos (a.poly.sub h))

theorem axis_free (a : Restored P B p h) (hx : x ∈ B) : x^2 * conj p ≠ p := by
  intro he
  have hu := roots_unit a.pos (a.poly.sub hx)
  rcases a.cover x hx with h'|h'
  · exact axis_forbidden a.general a.hp a.off h' hu (Or.inr a.hn) a.nz he
  exact axis_forbidden a.general a.hp a.off h' (by rw [norm_neg]; exact hu)
    (Or.inr a.hn) a.nz (by rwa [neg_sq])

theorem axis_not_fan (a : Restored P B p h) (hx : x ∈ B) : fan p x ≠ code p := by
  have hu := roots_unit a.pos (a.poly.sub hx)
  rcases a.cover x hx with h'|h'
  · exact axis_distinct a.general a.hp a.hn a.nz h' hu a.off
  have he := axis_distinct a.general a.hn (by rw [neg_neg];exact a.hp)
    (neg_ne_zero.mpr a.nz) h' (by rw [norm_neg];exact hu) (by rw [norm_neg];exact a.off)
  rwa [Filling.neg_fan,neg_neg,code_neg] at he

theorem axis (a : Restored P B p h) : code p ∈ roots h := by
  by_cases hm : code p ∈ codes (insert p B)
  · rw [codes_insert a.avoid] at hm
    rcases mem_union.mp hm with h|h
    · rw [a.poly.dirs] at h
      obtain ⟨t,ht,he⟩ := mem_image.mp h
      rw [←he,neg_one_mul]
      exact Moving.neg_root a.pos a.even ht
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    exact (a.axis_not_fan hx he).elim
  have hd : code p ∈ codes P := by
    rw [←pole_code a.nz]
    exact code_sub_mem a.hn a.hp (fun e => a.nz (neg_eq_self.mp e))
  have hc := card_le_card (insert_subset hd a.included)
  rw [card_insert_of_notMem hm] at hc
  have hs := saturated a.simple (subset_insert ..) (mem_insert_self ..) a.off a.pos a.poly
    (by have := a.size;omega)
  obtain ⟨t,ht,u,hu,hne,ht',hu'⟩ := hs.contacts
  rw [ht'.code_eq hu' hne a.nz]
  exact mul_mem_roots a.pos (a.poly.sub ht) (a.poly.sub hu)

theorem packet (a : Restored P B p h) :
    (∃ t ∈ roots h, ∃ u ∈ roots h, t ≠ u ∧ Touch p t ∧ Touch p u) ∧
    ∃ C ⊆ roots h \ B, (∀ x ∈ C, ∃ y ∈ B, Through p x y) ∧ h ≤ B.card+C.card+1 := by
  obtain ⟨T,ht,htc,hd⟩ := a.simple.fan_overlap (mem_insert_self ..) (subset_insert ..) a.avoid
  obtain ⟨U,hU,C,hC,hu,hc,hs,hs'⟩ := charged a.simple (subset_insert ..)
    (mem_insert_self ..) a.off a.pos a.poly ht hd
  have hr := card_sdiff_add_card_eq_card a.poly.sub
  rw [card_roots a.pos] at hr
  rw [a.poly.card a.pos] at htc
  have := card_le_card hC
  have := card_le_card a.included
  have := a.size
  refine ⟨?_,C,hC,hc,by omega⟩
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < U.card by omega)
  have hH := a.poly.sub (hU ht)
  obtain ⟨hu',hn⟩ := second_contact a.nz a.off (hu _ ht) (roots_unit a.pos hH)
  refine ⟨t,hH,code p/t,?_,hn,hu _ ht,hu'⟩
  rw [div_eq_mul_inv]
  exact mul_mem_roots a.pos a.axis (inv_mem_roots a.pos hH)

end Restored

end Hidden

end Directions
