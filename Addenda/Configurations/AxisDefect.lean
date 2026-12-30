module

public import Addenda.Configurations.AxisFormula

/-!
# A missing endpoint destroys at most one matched chord
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

theorem fixed_cap (ha : 0 ∉ A) (p : ℂ) : (A.filter fun x => x = mate p x).card ≤ 2 := by
  rcases (A.filter fun x => x = mate p x).eq_empty_or_nonempty with h|⟨z,hz⟩
  · rw [h];decide
  have hs (x) (hx : x ∈ A.filter fun x => x = mate p x) : x^2 = -p := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [pow_two]
    exact (mate_eq (show x ≠ 0 from fun e => ha (e ▸ hx))).mp he.symm
  refine (card_le_card (t := {z,-z}) ?_).trans card_le_two
  intro x hx
  simpa only [mem_insert,mem_singleton] using
    sq_eq_sq_iff_eq_or_eq_neg.mp ((hs _ hx).trans (hs _ hz).symm)

theorem mates_in (hh : 0 < h) (he : Even h) (hp : p ∈ roots h) (hx : x ∈ roots h) :
    mate p x ∈ roots h := by
  rw [mate,mem_roots hh,div_pow,he.neg_pow,(mem_roots hh).mp hx,(mem_roots hh).mp hp,div_one]

theorem losses (hh : 0 < h) (he : Even h) (hr : A ⊆ roots h) (hp : p ∈ roots h) :
    (A.filter fun x => mate p x ∉ A).card + A.card ≤ h := by
  rw [←card_roots hh,←card_sdiff_add_card_eq_card hr]
  refine Nat.add_le_add_right (card_le_card_of_injOn (mate p) ?_ ?_) _
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨mates_in hh he hp (hr hx),hn⟩
  have hn := neg_ne_zero.mpr (unit_ne (roots_unit hh hp))
  intro x hx y hy e
  change -p/x = -p/y at e
  rw [div_eq_mul_inv,div_eq_mul_inv] at e
  exact inv_injective (mul_left_cancel₀ hn e)

theorem edge_defect (hh : 0 < h) (he : Even h) (hr : A ⊆ roots h) (hp : p ∈ roots h) :
    2*A.card ≤ 2*(edges A p).card + h + 2 := by
  have ha : 0 ∉ A := fun hz => unit_ne (roots_unit hh (hr hz)) rfl
  rw [edge_count ha]
  have hs : A ⊆ (A.filter fun x => mate p x ∈ A ∧ x ≠ mate p x) ∪
      (A.filter fun x => mate p x ∉ A) ∪ (A.filter fun x => x = mate p x) := by
    intro x hx
    simp only [mem_union,mem_filter,hx,true_and]
    tauto
  have hi := (card_le_card hs).trans (card_union_le ..)
  have ht := hi.trans (Nat.add_le_add_right (card_union_le ..) _)
  have := fixed_cap ha p
  have := losses hh he hr hp
  omega

end Trace

end Directions
