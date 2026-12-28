module

public import Directions.Occupancy.Tangents
public import Directions.Occupancy.FanBound

/-!
# Every noncentral exception costs almost twice the circle size

A second use of the two-sample grid controls the fan overlap with all
chord directions, using the Plünnecke–Ruzsa estimate for the third power.
The remaining one-coset case is covered by charging holes and tangencies.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Grid

variable {A P : Finset ℂ} {p : ℂ}

theorem third_power_le {G : Type*} [CommGroup G] [DecidableEq G] {U : Finset G}
    (k : ℕ) (hn : U.Nonempty) (hl : (U * U).card ≤ k * U.card) : (U ^ 3).card ≤ k^3 * U.card := by
  have he := pluennecke_ruzsa_inequality_pow_mul hn U 3
  have hp : 0 < (U.card : ℚ≥0) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hh : ((U * U).card : ℚ≥0) / U.card ≤ k :=
    (div_le_iff₀ hp).mpr (by exact_mod_cast hl)
  have hc := he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _)
    hp.le)
  exact_mod_cast hc

theorem triple_axis (k : ℕ) (hk : 1 ≤ k) (hu : ∀ t ∈ A, ‖t‖ = 1)
    (ha : A.Nonempty) (hl : (codes A).card ≤ (k-1) * A.card) :
    ∃ Y : Finset ℂ, Y.card ≤ k^3 * A.card ∧ ∀ v ∈ A, ∀ d ∈ codes A, v * d ∈ Y := by
  obtain ⟨U, rfl⟩ := exists_lift hu
  have hn : U.Nonempty := by
    rw [← card_pos, ← card_coords]
    exact card_pos.mpr ha
  rw [card_codes_units hu, card_coords] at hl
  have hx := third_power_le k hn (by
    have := full_card_le U
    rw [Nat.sub_mul,one_mul] at hl
    have hl' := Nat.mul_le_mul_right U.card hk
    rw [one_mul] at hl'
    omega)
  refine ⟨(coords (U ^ 3)).image (-·), ?_, ?_⟩
  · rwa [card_image_of_injective _ neg_injective, card_coords, card_coords]
  intro v hv d hd
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
  rw [codes_units hu] at hd
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
  rw [mul_neg]
  have ht : x * y ∈ U ^ 3 := by
    rw [pow_succ', sq]
    exact mul_mem_mul hx (restricted_subset _ hy)
  exact mem_image_of_mem _ (mem_coords.mpr ht)

theorem all_rotated_hits {Y : Finset ℂ} {s : ℕ} (hg : General P) (hs : A ⊆ P)
    (hu : ∀ t ∈ A, ‖t‖ = 1) (hp : p ∈ P) (hn : p ∉ A)
    (hy : ∀ v ∈ A, ∀ d ∈ codes A, v * d ∈ Y)
    (hl : (codes P).card + 32 * s + 2 ≤ A.card + (codes A).card) :
    ∀ i ∈ A ×ˢ A, Hits (rotated p i) ((productAxis A).image chart) (Y.image chart) (32 * s) := by
  obtain ⟨T, ht, hc, he⟩ := hg.fan_overlap hp hs hn
  intro i hi
  obtain ⟨hi, hj⟩ := mem_product.mp hi
  have hnt : p ∉ T := fun h => hn (ht h)
  exact circleRatio_hits (T := T) (by omega) (hu _ hi) (hu _ hj) (fun _ h => hu _ (ht h))
    hnt (hg.fan_injective hp (ht.trans hs) hnt)
    (fun _ h => productAxis_mem hu hi (ht h)) (fun _ h => hy _ hj _ (he _ h))

theorem force_aux {s K k : ℕ} (hg : General P) (hs : A ⊆ P) (hu : ∀ t ∈ A, ‖t‖ = 1)
    (hp : p ∈ P) (h0 : p ≠ 0) (hn : ‖p‖ ≠ 1)
    (ha0 : 0 < A.card) (hk : 1 ≤ k) (hK : 0 < K) (hs8 : 8 ≤ s)
    (hxk : k * A.card ≤ K*s) (hyk : k^3*A.card ≤ K*s)
    (hm : (codes P).card ≤ (k-1) * A.card)
    (hl : (codes P).card + 32*s + 2 ≤ A.card + (codes A).card) :
    s ≤ k * k^3 * (K * 8) ^ 2 * 2 := by
  have hc := card_le_card (codes_mono hs)
  obtain ⟨Y, hy, hY⟩ := triple_axis k hk hu (card_pos.mp ha0) (by omega)
  have hx : ((productAxis A).image chart).card ≤ k * A.card :=
    card_image_le.trans ((card_union_le ..).trans
      ((Nat.add_le_add card_image_le card_image_le).trans (by
        rw [Nat.sub_mul,one_mul] at hm
        have hkk := Nat.mul_le_mul_right A.card hk
        rw [one_mul] at hkk
        omega)))
  have hy' : (Y.image chart).card ≤ k^3 * A.card := card_image_le.trans hy
  have hnt : p ∉ A := fun h => hn (hu _ h)
  have hb := pair_bound hK hs8
    (hx.trans hxk) (hy'.trans hyk)
    (all_rotated_hits hg hs hu hp hnt hY hl)
    (fun _ _ => Ratio.complex_orderable _) (two_per_pair h0 hn hu)
  rw [card_product] at hb
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ha0 ha0)
  exact hb.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy'))).trans_eq
    (by ring))

theorem forced_small_chords (hg : General P) (hs : A ⊆ P) (hu : ∀ t ∈ A, ‖t‖ = 1)
    (hp : p ∈ P) (h0 : p ≠ 0) (hn : ‖p‖ ≠ 1)
    (ha : 10 ^ 13 ≤ A.card) (hm : (codes P).card + 3 ≤ 2 * A.card) :
    2 * (codes A).card < 3 * A.card := by
  by_contra! hwide
  have := force_aux (s := A.card / 64) hg hs hu hp h0 hn (by omega)
    (by decide : 1 ≤ 3) (by decide : 0 < 1800) (by omega) (by omega) (by norm_num; omega)
    (by norm_num; omega) (by omega)
  omega

theorem forced_small_chords_wide (hg : General P) (hs : A ⊆ P) (hu : ∀ t ∈ A, ‖t‖ = 1)
    (hp : p ∈ P) (h0 : p ≠ 0) (hn : ‖p‖ ≠ 1)
    (ha : 10 ^ 16 ≤ A.card) (hm : 10 * (codes P).card ≤ 21 * A.card) :
    2 * (codes A).card < 3 * A.card := by
  by_contra! hwide
  have := force_aux (s := A.card / 100) hg hs hu hp h0 hn (by omega)
    (by decide : 1 ≤ 4) (by decide : 0 < 7000) (by omega) (by omega) (by norm_num; omega)
    (by norm_num; omega) (by omega)
  omega

end Grid

/-- A large circle and one noncentral point off it always give ≥ 2a-2 directions. -/
theorem off_centre_sharp {A P : Finset ℂ} {p : ℂ}
    (hg : General P) (hs : A ⊆ P) (hu : ∀ t ∈ A, ‖t‖ = 1) (h1 : 1 ∈ A)
    (hp : p ∈ P) (h0 : p ≠ 0) (hn : ‖p‖ ≠ 1) (ha : 10 ^ 13 ≤ A.card) :
    2 * A.card ≤ (lines P).card + 2 := by
  rw [card_lines]
  by_contra! hm
  have hc := Grid.forced_small_chords hg hs hu hp h0 hn ha (by omega)
  obtain ⟨h, hh, he | ⟨g, he⟩⟩ := circle_structure hu h1 (by unfold productThreshold; omega)
    (by omega)
  · have := one_layer_external hg hs hp hn hh he
    omega
  · have := he.size hh (unit_ne (hu _ he.mem))
    rw [he.card] at hc
    omega

end Directions
