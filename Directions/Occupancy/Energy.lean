module

public import Directions.Occupancy.Scherk
public import Directions.Occupancy.Intersections

/-!
# Elementary second moments for restricted products

The quotient multiplicities and the full product multiplicities have the
same second moment. We will make use of two extra facts when a diagonal
product is missing. First, every quotient has many representations. Second,
the product multiplicity on a certain translate of A is small on average.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Energy

open Incidence

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {A B : Finset G} {x y d : G}

def r (A : Finset G) (d : G) := (A ∩ translate d A).card
def s (A : Finset G) (d : G) := (A.filter fun i => d ∈ translate i A).card
def energy (A : Finset G) := ∑ d ∈ A / A, (r A d) ^ 2

theorem translate_inter (d : G) (A B : Finset G) :
    translate d (A ∩ B) = translate d A ∩ translate d B := by
  ext
  rw [mem_translate_inv, mem_inter, mem_inter, mem_translate_inv, mem_translate_inv]

theorem r_inter (A : Finset G) (x y : G) :
    (translate x A ∩ translate y A).card = r A (x / y) := by
  rw [← card_translate y⁻¹, translate_inter, translate_trans, translate_trans y⁻¹ y,
    inv_mul_cancel, translate_one, inter_comm, div_eq_mul_inv, mul_comm x]
  rfl

theorem r_inv (A : Finset G) (d : G) : r A d⁻¹ = r A d := by
  rw [r, ← card_translate d, translate_inter, translate_trans, mul_inv_cancel, translate_one,
    inter_comm]
  rfl

theorem r_filter (A : Finset G) (d : G) :
    r A d = (A.filter fun i => d ∈ translate i⁻¹ A).card := by
  rw [← r_inv, r]
  congr 1
  ext i
  simp only [mem_inter, mem_filter, mem_translate_inv, inv_inv, mul_comm d i]

theorem quot_subset (A : Finset G) (i : G) (hi : i ∈ A) : translate i⁻¹ A ⊆ A / A := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_translate_iff.mp hz
  rw [mul_comm, ← div_eq_mul_inv]
  exact div_mem_div hy hi

theorem sum_r (A : Finset G) : ∑ d ∈ A / A, r A d = A.card ^ 2 := by
  simp_rw [r_filter]
  rw [← count_both A _ (fun i => translate i⁻¹ A) (quot_subset A)]
  simp [sq]

theorem sum_s (A : Finset G) : ∑ d ∈ A * A, s A d = A.card ^ 2 := by
  unfold s
  rw [← count_both A _ (fun i => translate i A) (fun _ hi => translate_subset_mul hi)]
  simp [sq]

theorem energy_eq (A : Finset G) : energy A = ∑ d ∈ A * A, (s A d) ^ 2 := by
  unfold energy s
  simp_rw [r_filter]
  rw [count_pairs _ _ (fun i => translate i⁻¹ A) (quot_subset A),
    count_pairs A _ (fun i => translate i A) (fun _ hi => translate_subset_mul hi)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [r_inter, r_inter, show i⁻¹ / j⁻¹ = (i / j)⁻¹ by simp [div_eq_mul_inv, mul_comm], r_inv]

theorem s_quot_sum (A : Finset G) : ∑ d ∈ A, s A d = ∑ d ∈ A, r A d := by
  have hs (d : G) : A.filter (fun i => d ∈ translate i A) =
      A.filter (fun i => d ∈ A ∩ translate i A) ∨ d ∉ A := by
    by_cases hd : d ∈ A
    · left; simp [hd]
    · exact Or.inr hd
  unfold r
  rw [count_both A A (fun i => A ∩ translate i A) (fun _ _ => inter_subset_left)]
  exact sum_congr rfl (fun d hd => congrArg Finset.card ((hs d).resolve_right (not_not.mpr hd)))

theorem r_le (A : Finset G) (d : G) : r A d ≤ A.card := card_le_card inter_subset_left

theorem r_lower (hd : d ∈ A / A) : 2 * A.card ≤ r A d + (restricted A).card + 2 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_div.mp hd
  have hs (x : G) (hx : x ∈ A) : translate x A ⊆ insert (x * x) (restricted A) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_translate_iff.mp hz
    by_cases he : x = y
    · subst y; exact mem_insert_self ..
    exact mem_insert_of_mem (mul_mem_restricted hx hy he)
  have hsub : translate x A ∪ translate y A ⊆ insert (x * x) (insert (y * y) (restricted A)) := by
    refine union_subset ((hs x hx).trans (insert_subset_insert _ (subset_insert ..)))
      ((hs y hy).trans (subset_insert ..))
  have hcard := (card_le_card hsub).trans (card_insert_le _ _)
  have hi := card_insert_le (y * y) (restricted A)
  have ht := card_inter_add_card_union (translate x A) (translate y A)
  rw [card_translate, card_translate, r_inter] at ht
  omega

theorem square_of_inverse (hm : 1 ∈ missing A) (hx : x ∈ A) (hi : x⁻¹ ∈ A) : x * x = 1 := by
  have he := eq_of_missing hx hi (show x * x⁻¹ ∈ missing A by rw [mul_inv_cancel]; exact hm)
  exact (congrArg (x * ·) he).trans (mul_inv_cancel _)

theorem quotient_size (hsq : SquareBound G) (h1 : 1 ∈ A) (hm : 1 ∈ missing A) :
    2 * A.card ≤ (A / A).card + 2 := by
  have he : (A ∩ A⁻¹).card ≤ 2 := by
    apply hsq _ 1
    intro x hx
    obtain ⟨hx, hi⟩ := mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_inv.mp hi
    exact square_of_inverse hm hx (by rwa [inv_inv])
  have hs : A ∪ A⁻¹ ⊆ A / A := by
    apply union_subset
    · exact fun x hx => by simpa using div_mem_div hx h1
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_inv.mp hx
      simpa using div_mem_div h1 hy
  have := card_le_card hs
  have ha := card_inter_add_card_union A A⁻¹
  rw [card_inv] at ha
  omega

theorem degree_bound (hsq : SquareBound G) (hm : 1 ∈ missing A) (d : G) :
    s A d + r A d ≤ A.card + 2 := by
  let X := A.filter (fun i => d ∈ translate i A)
  let Y := A ∩ translate d A
  have hb : (X ∩ Y).card ≤ 2 := by
    have he : (translate d⁻¹ (X ∩ Y)).card ≤ 2 := by
      apply hsq _ 1
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_translate_iff.mp hz
      obtain ⟨hx, hy⟩ := mem_inter.mp hi
      apply square_of_inverse hm
      · exact mem_translate_inv.mp (mem_inter.mp hy).2
      · rw [mul_inv_rev, inv_inv]
        exact mem_translate_inv.mp (mem_filter.mp hx).2
    rwa [card_translate] at he
  have ha : (X ∪ Y).card ≤ A.card :=
    card_le_card (union_subset (filter_subset ..) inter_subset_left)
  have := card_inter_add_card_union X Y
  change X.card + Y.card ≤ _
  omega

theorem partial_sum (hsq : SquareBound G) (hm : 1 ∈ missing A) :
    2 * ∑ x ∈ A, s A x ≤ A.card * (A.card + 2) := by
  have he : (∑ x ∈ A, (s A x + r A x)) ≤ A.card * (A.card + 2) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun d _ => degree_bound hsq hm d)
  rw [sum_add_distrib, ← s_quot_sum, ← two_mul] at he
  exact he

theorem r_upper (A : Finset G) (hd : d * d ≠ 1) :
    2 * r A d + (missing A).card ≤ 2 * A.card := by
  let X := A ∩ translate d A
  let Y := A ∩ translate d⁻¹ A
  have hs : missing A ⊆ (A \ (X ∩ Y)).image (fun x => x * x) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := exists_square_of_missing hz
    refine mem_image.mpr ⟨b, mem_sdiff.mpr ⟨hb, ?_⟩, rfl⟩
    intro hm
    obtain ⟨hx, hy⟩ := mem_inter.mp hm
    have ha := mem_translate_inv.mp (mem_inter.mp hx).2
    have hc := mem_translate_inv.mp (mem_inter.mp hy).2
    rw [inv_inv] at hc
    have he : d⁻¹ * b * (d * b) = b * b := by rw [mul_mul_mul_comm, inv_mul_cancel, one_mul]
    have hh := eq_of_missing ha hc (he ▸ hz)
    exact hd ((congrArg (d * ·) (mul_right_cancel hh).symm).trans (mul_inv_cancel _))
  have hle := (card_le_card hs).trans card_image_le
  have he := card_sdiff_add_card_eq_card (show X ∩ Y ⊆ A from inter_subset_left.trans inter_subset_left)
  have hb := card_le_card (show X ∪ Y ⊆ A from union_subset inter_subset_left inter_subset_left)
  have hc := card_inter_add_card_union X Y
  have hx : X.card = r A d := rfl
  have hy : Y.card = r A d := r_inv _ _
  omega

end Energy
end Directions
