module

public import Directions.Occupancy.PairRigidity

/-!
# A quantitative two-thirds bound off the centre

No subgroup structure is required. Use the directions from the anchor 1 to
A without that anchor. The fan from p must overlap them in at least 2a-m-1
directions. Both independent rotations can be taken from A itself since both
axes are then contained in a set of size at most m+a.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Grid

variable {P A : Finset ℂ} {p : ℂ}

def productAxis (A : Finset ℂ) :=
  (codes A).image (-·) ∪ A.image (· ^ 2)

theorem productAxis_mem (hu : ∀ t ∈ A, ‖t‖ = 1) {u t : ℂ} (hu' : u ∈ A) (ht : t ∈ A) :
    u * t ∈ productAxis A := by
  by_cases h : u = t
  · subst u; rw [← sq]
    exact mem_union_right _ (mem_image_of_mem _ ht)
  · apply mem_union_left
    exact mem_image.mpr ⟨_, code_sub_mem hu' ht h,
      by rw [code_chord (hu _ hu') (hu _ ht) h, neg_neg]⟩

theorem productAxis_card (hs : A ⊆ P) (hm : (codes P).card ≤ 2 * A.card) :
    (productAxis A).card ≤ 3 * A.card := by
  have := card_le_card (codes_mono hs)
  exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))

theorem anchor_overlap (hg : General P) (hs : A ⊆ P) (hu : ∀ t ∈ A, ‖t‖ = 1)
    (h1 : 1 ∈ A) (hp : p ∈ P) (hn : p ∉ A) :
    ∃ T ⊆ A, 2 * A.card ≤ (codes P).card + T.card + 1 ∧
      ∀ t ∈ T, fan p t ∈ (A.erase 1).image (-·) := by
  have hE : (A.erase 1).image (-·) ⊆ codes P := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    have he := code_sub_mem (hs hy) (hs h1) hne
    rwa [code_chord (hu y hy) norm_one hne, mul_one] at he
  obtain ⟨T, ht, hc, he⟩ := overlap (hg.fan_injective hp hs hn)
    (fun _ hx => code_sub_mem (hs hx) hp (fun he => hn (he ▸ hx))) hE
  rw [card_image_of_injective _ neg_injective, card_erase_of_mem h1] at hc
  exact ⟨T, ht, by omega, he⟩

theorem rotated_hits (hg : General P) (hs : A ⊆ P) (hu : ∀ t ∈ A, ‖t‖ = 1)
    (h1 : 1 ∈ A) (hp : p ∈ P) (hn : p ∉ A) {s : ℕ}
    (hl : (codes P).card + 32 * s + 3 ≤ 2 * A.card) :
    ∀ i ∈ A ×ˢ A, Hits (rotated p i) ((productAxis A).image chart)
      (((productAxis A).image (-·)).image chart) (32 * s) := by
  obtain ⟨T, ht, hc, he⟩ := anchor_overlap hg hs hu h1 hp hn
  intro i hi
  obtain ⟨hi, hj⟩ := mem_product.mp hi
  have hnt : p ∉ T := fun h => hn (ht h)
  refine circleRatio_hits (T := T) (by omega) (hu _ hi) (hu _ hj) (fun _ h => hu _ (ht h))
    hnt (hg.fan_injective hp (ht.trans hs) hnt)
    (fun _ h => productAxis_mem hu hi (ht h)) ?_
  intro t hm
  obtain ⟨y, hy, hy'⟩ := mem_image.mp (he _ hm)
  rw [← hy', mul_neg]
  exact mem_image_of_mem _ (productAxis_mem hu hj (mem_erase.mp hy).2)

theorem fan_cubic (hg : General P) (hs : A ⊆ P) (hu : ∀ t ∈ A, ‖t‖ = 1)
    (h1 : 1 ∈ A) (hp : p ∈ P) (h0 : p ≠ 0) (hn : ‖p‖ ≠ 1) {s : ℕ}
    (hs8 : 8 ≤ s) (hl : (codes P).card + 32 * s + 3 ≤ 2 * A.card) :
    s ^ 3 ≤ 18432 * A.card ^ 2 := by
  have hnt : p ∉ A := fun h => hn (hu _ h)
  have hsize := productAxis_card hs (by omega)
  let K := 3 * A.card / s + 1
  have hs0 : 0 < s := by omega
  have ha0 : 0 < A.card := card_pos.mpr ⟨1, h1⟩
  have hk : 0 < K := Nat.succ_pos _
  have hK : 3 * A.card ≤ K * s := by
    unfold K
    exact (Nat.div_lt_iff_lt_mul hs0).mp (Nat.lt_succ_self _) |>.le
  have hk' : K * s ≤ 4 * A.card := by
    unfold K
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self (3 * A.card) s
    omega
  have hx : ((productAxis A).image chart).card ≤ 3 * A.card := card_image_le.trans hsize
  have hy : (((productAxis A).image (-·)).image chart).card ≤ 3 * A.card :=
    card_image_le.trans (card_image_le.trans hsize)
  have hb := pair_bound hk hs8 (hx.trans hK) (hy.trans hK)
    (rotated_hits hg hs hu h1 hp hnt hl) (fun _ _ => Ratio.complex_orderable _)
    (two_per_pair h0 hn hu)
  rw [card_product] at hb
  have hh : s ≤ 1152 * K ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ha0 ha0)
    refine hb.trans ?_
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy))).trans_eq
      (by ring)
  calc
    _ = s * s ^ 2 := by ring
    _ ≤ (1152 * K ^ 2) * s ^ 2 := Nat.mul_le_mul_right _ hh
    _ = 1152 * (K * s) ^ 2 := by ring
    _ ≤ 1152 * (4 * A.card) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk' 2)
    _ = _ := by ring

end Grid

/-- If A is on the circle and P has a noncentral off-circle point, then the
total number m of directions is at least 2|A| - 1000 |A|^(2/3).
The natural-number subtraction here is truncated at zero. -/
theorem off_centre_cubic {P A : Finset ℂ} {p : ℂ} (hg : General P)
    (hs : A ⊆ P) (hu : ∀ t ∈ A, ‖t‖ = 1)
    (h1 : 1 ∈ A) (hp : p ∈ P) (h0 : p ≠ 0) (hn : ‖p‖ ≠ 1) :
    (2 * A.card - (lines P).card) ^ 3 ≤ 1000 ^ 3 * A.card ^ 2 := by
  rw [card_lines]
  let s := (2 * A.card - (codes P).card - 3) / 32
  by_cases hs8 : 8 ≤ s
  · have hl : (codes P).card + 32 * s + 3 ≤ 2 * A.card := by unfold s at *; omega
    have hv := Grid.fan_cubic hg hs hu h1 hp h0 hn hs8 hl
    have hx : 2 * A.card - (codes P).card ≤ 37 * s := by unfold s at *; omega
    calc
      _ ≤ (37 * s) ^ 3 := Nat.pow_le_pow_left hx _
      _ = 37 ^ 3 * s ^ 3 := mul_pow _ _ _
      _ ≤ 37 ^ 3 * (18432 * A.card ^ 2) := Nat.mul_le_mul_left _ hv
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
  · have hle : 2 * A.card - (codes P).card ≤ 1000 := by unfold s at *; omega
    have hpos : 1 ≤ A.card := card_pos.mpr ⟨1, h1⟩
    exact (Nat.pow_le_pow_left hle _).trans (Nat.le_mul_of_pos_right _ (by positivity))

end Directions
