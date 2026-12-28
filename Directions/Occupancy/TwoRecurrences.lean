module

public import Directions.Occupancy.Vandermonde
public import Directions.Occupancy.Scherk

/-!
# Restricted products via two moment recurrences

This is the one-extra-zero range of the argument of Yujie Wang,
"On three conjectures of Lev on restricted sumsets", Section 2,
arXiv:2612.06900. We stop at |A|+|B|-4. In this range both F₁ and F₂
vanish identically. Therefore the product of the two moment sequences
stays zero by induction. No periodicity argument is needed.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Moments

variable {G K : Type*} [CommGroup G] [DecidableEq G] [Field K]
variable {A B R : Finset G} {f : G →* K} {u v : G → K}

def node (f : G →* K) (p : G × G) := f (p.1 * p.2)

def diff (f : G →* K) (u v : G → K) (j : ℕ) (p : G × G) :=
  u p.1 * v p.2 * (f p.2 - f p.1) * f p.2 ^ j

omit [DecidableEq G] in
theorem factor (i j : ℕ) :
    seq (A ×ˢ B) (node f) (diff f u v j) i =
      seq A f u i * seq B f v (i + j + 1) - seq A f u (i+1) * seq B f v (i+j) := by
  simp only [seq, sum_product, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [node, diff, map_mul, mul_pow, pow_add, pow_one]
  ring

omit [DecidableEq G] in
theorem recurrence (hr : ∀ x ∈ A, ∀ y ∈ B, x ≠ y → x * y ∈ R)
    (hc : R.card + 4 < A.card + B.card)
    (hu : ∀ i, i+1 < A.card → seq A f u i = 0)
    (hv : ∀ i, A.card ≤ i+2 → i+3 < A.card + B.card → seq B f v i = 0)
    (i j : ℕ) (hj : j ≤ 1) :
    seq A f u i * seq B f v (i+j+1) = seq A f u (i+1) * seq B f v (i+j) := by
  classical
  rw [← sub_eq_zero, ← factor]
  refine propagate (R.image f) ?_ ?_ i
  · rintro ⟨x,y⟩ hxy hn
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have hne : x ≠ y := fun he => hn (by simp [diff, he])
    exact mem_image_of_mem f (hr x hx y hy hne)
  intro k hk
  have hkr := hk.trans_le (card_image_le (s := R) (f := f))
  rw [factor]
  by_cases h : k+2 < A.card
  · rw [hu k (by omega), hu (k+1) h]; ring
  rw [hv (k+j+1) (by omega) (by omega), hv (k+j) (by omega) (by omega)]
  ring

theorem zero_products {U V : ℕ → K} (h0 : U 0 = 0)
    (h : ∀ i j : ℕ, j ≤ 1 → U i * V (i+j+1) = U (i+1) * V (i+j)) (i : ℕ) :
    U i * V i = 0 := by
  induction i with
  | zero => rw [h0, zero_mul]
  | succ i ih =>
    have h1 : U i * V (i+1) = U (i+1) * V i := h i 0 (by decide)
    have h2 : U i * V (i+1+1) = U (i+1) * V (i+1) := h i 1 le_rfl
    rcases mul_eq_zero.mp ih with hu | hv
    · rw [← h2, hu, zero_mul]
    rw [hv, mul_zero] at h1
    rcases mul_eq_zero.mp h1 with hu | hv'
    · rw [← h2, hu, zero_mul]
    rw [hv', mul_zero]

def shifted (B : Finset G) (f : G →* K) (a : ℕ) (y : G) :=
  weight B f y / f y ^ (a - 2)

theorem shifted_initial (hf : Function.Injective f) {a i : ℕ} (ha : 2 ≤ a)
    (hi : a ≤ i+2) (hi' : i+3 < a + B.card) : seq B f (shifted B f a) i = 0 := by
  refine Eq.trans ?_ (initial hf (S := B) (i := i-(a-2)) (by omega))
  refine sum_congr rfl fun y _ => ?_
  have h : f y ≠ 0 := (Group.isUnit y).map f |>.ne_zero
  unfold shifted
  conv_lhs => rw [show i = a-2+(i-(a-2)) by omega, pow_add]
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ h)]

theorem unique_bound (hf : Function.Injective f)
    (hr : ∀ x ∈ A, ∀ y ∈ B, x ≠ y → x * y ∈ R)
    (ha : 2 ≤ A.card) {x y : G} (hx : x ∈ A) (hy : y ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = x * y → a = x ∧ b = y) :
    A.card + B.card ≤ R.card + 4 := by
  by_contra! hc
  let u := weight A f
  let v := shifted B f A.card
  have hu (i : ℕ) (hi : i+1 < A.card) : seq A f u i = 0 := initial hf hi
  have hv (i : ℕ) (hi : A.card ≤ i+2) (hi' : i+3 < A.card + B.card) :
      seq B f v i = 0 := shifted_initial hf ha hi hi'
  have hz := zero_products (U := seq A f u) (V := seq B f v) (hu 0 (by omega))
    (recurrence hr hc hu hv)
  let w (p : G × G) := u p.1 * v p.2
  have hzero (i : ℕ) : seq (A ×ˢ B) (node f) w i = 0 := by
    refine Eq.trans ?_ (hz i)
    simp only [seq, sum_product, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [w, node, map_mul, mul_pow]
    ring
  have he : w (x,y) = 0 := by
    refine isolate (mem_product.mpr ⟨hx,hy⟩) ?_ hzero
    rintro ⟨a,b⟩ hab he
    obtain ⟨he, he'⟩ := huniq a (mem_product.mp hab).1 b (mem_product.mp hab).2 (hf he)
    exact Prod.ext he he'
  have hn : f y ≠ 0 := (Group.isUnit y).map f |>.ne_zero
  exact mul_ne_zero (weight_ne hf x) (div_ne_zero (weight_ne hf y) (pow_ne_zero _ hn)) he

theorem missing_lower (hf : Function.Injective f)
    (hsq : SquareBound G) (hm : (missing A).Nonempty) :
    2 * A.card ≤ (restricted A).card + 5 := by
  by_cases ha : 2 ≤ A.card
  · obtain ⟨d, hd⟩ := hm
    obtain ⟨x, hx, rfl⟩ := exists_square_of_missing hd
    let S := A.filter (fun y => y*y = x*x)
    let B := A \ S.erase x
    have hs := hsq S (x*x) (fun _ hy => (mem_filter.mp hy).2)
    have hxs : x ∈ S := mem_filter.mpr ⟨hx, rfl⟩
    have hxb : x ∈ B := mem_sdiff.mpr ⟨hx, by simp⟩
    have hl := unique_bound (B := B) (R := restricted A) hf
      (fun _ h _ h' => mul_mem_restricted h (mem_sdiff.mp h').1) ha hx hxb (by
        intro a h b h' he
        have h₁ := (mem_sdiff.mp h').1
        have hab := eq_of_missing h h₁ (show a * b ∈ missing A by rwa [he])
        have hbx : b = x := by
          by_contra hn
          exact (mem_sdiff.mp h').2 (mem_erase.mpr ⟨hn, mem_filter.mpr ⟨h₁, by rwa [hab] at he⟩⟩)
        exact ⟨hab.trans hbx, hbx⟩)
    have hc := card_sdiff_add_card_eq_card
      (show S.erase x ⊆ A from (erase_subset ..).trans (filter_subset ..))
    rw [card_erase_of_mem hxs] at hc
    unfold B at hl
    omega
  omega

theorem no_missing (hf : Function.Injective f) (hsq : SquareBound G)
    (hm : (restricted A).card + 5 < 2 * A.card) : A * A = restricted A := by
  refine Subset.antisymm ?_ (restricted_subset A)
  intro d hd
  by_contra hn
  exact (not_le.mpr hm) (missing_lower hf hsq ⟨d, mem_sdiff.mpr ⟨hd, hn⟩⟩)

end Moments

end Directions
