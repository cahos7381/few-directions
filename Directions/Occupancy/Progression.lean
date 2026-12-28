module

public import Directions.Occupancy.Fragment

/-!
# A one-point boundary gives an interval in a generating direction
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace TwoAtom

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {U X A : Finset G} {d u : G}

omit [DecidableEq G] in
theorem power_card (hu : IsFiniteSubgroup U) (hd : d ∈ U) : d^U.card = 1 := by
  let : Fintype ↥hu.subgroup := inferInstanceAs (Fintype ↥U)
  have hcard : Fintype.card ↥hu.subgroup = U.card := Fintype.card_coe U
  let t : ↥hu.subgroup := ⟨d,hd⟩
  have ht : t ^ U.card = 1 := by rw [← hcard]; exact pow_card_eq_one
  exact congrArg Subtype.val ht

theorem cyclic_step (hu : IsFiniteSubgroup U) (hd : d ∈ U) (hg : Generates U {1,d})
    : (range U.card).image (d^·) = U := by
  let S := (range U.card).image (d^·)
  have hsub : S ⊆ U := image_subset_iff.mpr fun i _ =>
    (show d^i ∈ hu.subgroup from hu.subgroup.pow_mem hd i)
  have hpos := card_pos.mpr hu.nonempty
  have h1 : 1 ∈ S := mem_image.mpr ⟨0, mem_range.mpr hpos, pow_zero d⟩
  have hn := power_card hu hd
  have hs : ({1,d} : Finset G) ⊆ U := by
    simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hu.one_mem, hd⟩
  have hstab : ({1,d} : Finset G)*S ⊆ S := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hx
    rcases mem_insert.mp ha with rfl | ha
    · rwa [one_mul]
    rw [mem_singleton] at ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    rw [ha, ← pow_succ']
    rcases (Nat.succ_le_of_lt (mem_range.mp hi)).eq_or_lt with h | h
    · rwa [show i+1 = U.card from h, hn]
    exact mem_image_of_mem _ (mem_range.mpr h)
  exact Subset.antisymm hsub ((subset_mul_right U h1).trans (stabilize S hu hg hs hstab))

theorem power_injective (hu : IsFiniteSubgroup U) (hd : d ∈ U) (hg : Generates U {1,d}) :
    Set.InjOn (fun i : ℕ => d^i) ↑(range U.card) := by
  rw [← card_image_iff, cyclic_step hu hd hg, card_range]

theorem step (hu : IsFiniteSubgroup U) (ha : A ⊆ U) (h1 : 1 ∈ A)
    (hv : Valid U A A) (hl : (A*A).card < A.card + A.card) (he : Expands U A) :
    ∃ d ∈ U, Generates U {1,d} ∧ ∃ u ∈ A, u ∉ translate d A ∧
      (A \ translate d A).card ≤ 1 := by
  obtain ⟨X, hx, hc, hs, hg, hle⟩ := two_fragment hu ha h1 hv hl he
  obtain ⟨d, hd, hd1⟩ : ∃ d ∈ X, d ≠ 1 := by
    obtain ⟨d, hd⟩ := card_pos.mp (show 0 < (X.erase 1).card by
      rw [card_erase_of_mem hx, hc]; decide)
    exact ⟨_, (mem_erase.mp hd).2, (mem_erase.mp hd).1⟩
  have heq : ({1,d} : Finset G) = X := eq_of_subset_of_card_le
    (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hx, hd⟩) (by rw [hc,card_pair hd1.symm])
  have ht := hs hd
  rw [← heq] at hg
  have hsub : A ∪ translate d A ⊆ A*X := by
    rw [mul_comm A X]
    exact union_subset (subset_mul_right A hx) (translate_subset_mul hd)
  have hb := card_union_add_card_inter (translate d A) A
  rw [card_translate, union_comm] at hb
  have hb' := card_le_card hsub
  have hc' : (A \ translate d A).card ≤ 1 := by rw [card_sdiff]; omega
  have hn : ¬ A ⊆ translate d A := by
    intro h
    have ht' := eq_of_subset_of_card_le h (card_translate ..).le
    have hsat : X*A ⊆ A := by
      intro z hz
      obtain ⟨x, hx', y, hy, rfl⟩ := mem_mul.mp hz
      rw [← heq, mem_insert, mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · rwa [one_mul]
      exact ht'.symm.subset (mem_translate hy)
    rw [heq] at hg
    exact hv.proper h1 ((subset_mul_right U h1).trans (stabilize A hu hg hs hsat))
  obtain ⟨u, h₁, h₂⟩ := not_subset.mp hn
  exact ⟨_, ht, hg, u, h₁, h₂, hc'⟩

theorem interval (hu : IsFiniteSubgroup U) (ha : A ⊆ U) (h1 : 1 ∈ A)
    (hv : Valid U A A) (hl : (A*A).card < A.card + A.card) (he : Expands U A) :
    ∃ d ∈ U, Generates U {1,d} ∧ ∃ u ∈ A,
      (range A.card).image (fun i : ℕ => d^i * u) = A := by
  obtain ⟨d, hd, hg, u, hu', hn, hc⟩ := step hu ha h1 hv hl he
  let f (i : ℕ) := d^i * u
  have hp := card_pos.mpr hu.nonempty
  have hinj : Set.InjOn f ↑(range U.card) := by
    intro x hx y hy he
    exact power_injective hu hd hg hx hy (mul_right_cancel he)
  have hf : f 0 = u := by simp [f]
  have hprev (i : ℕ) (hi : i + 1 < U.card) (hi' : f (i+1) ∈ A) : f i ∈ A := by
    have hmem : f (i+1) ∈ translate d A := by
      by_contra h
      have he := card_le_one_iff.mp hc (mem_sdiff.mpr ⟨hi', h⟩) (mem_sdiff.mpr ⟨hu', hn⟩)
      have ht := hinj (mem_range.mpr hi) (mem_range.mpr hp) (he.trans hf.symm)
      omega
    rw [show f (i+1) = d * f i by unfold f; rw [pow_succ', mul_assoc],
      mem_translate_self] at hmem
    exact hmem
  have hdown (i : ℕ) (hi : i < U.card) (hi' : f i ∈ A) :
      ∀ j, j ≤ i → f j ∈ A := by
    induction i with
    | zero => exact fun j hj => by rwa [show j = 0 by omega]
    | succ i ih =>
      intro j hj
      rcases hj.eq_or_lt with rfl | h
      · exact hi'
      exact ih (by omega) (hprev i hi hi') j (by omega)
  have hs : A ⊆ (range A.card).image f := by
    intro z hz
    obtain ⟨i, hi, he⟩ := mem_image.mp ((cyclic_step hu hd hg).symm.subset
      (hu.div_mem (ha hz) (ha hu')))
    have hz' : f i = z := by unfold f; rw [he,div_mul_cancel]
    have hsub : (range (i+1)).image f ⊆ A := image_subset_iff.mpr (fun j hj =>
      hdown i (mem_range.mp hi) (by rwa [hz']) j (Nat.le_of_lt_succ (mem_range.mp hj)))
    have hle := card_le_card hsub
    rw [card_image_of_injOn (hinj.mono (show (↑(range (i+1)) : Set ℕ) ⊆ ↑(range U.card)
      from range_mono (mem_range.mp hi))), card_range] at hle
    exact mem_image.mpr ⟨i, mem_range.mpr hle, hz'⟩
  exact ⟨d, hd, hg, u, hu', (eq_of_subset_of_card_le hs (card_image_le.trans_eq
    (card_range _))).symm⟩

end TwoAtom

end Directions
