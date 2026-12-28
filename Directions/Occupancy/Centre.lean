module

public import Directions.Occupancy.Circle
public import Directions.Occupancy.Upper

/-!
# How a centre forces a quarter turn

Adding the origin to a set A on the unit circle adds all squares of elements
of A to the set of direction codes. General position makes this squaring
injective on A. In the two-coset alternative the extra directions have to
overlap the chord directions, and this forces the rotation angle modulo H.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {A B S : Finset ℂ} {x y g : ℂ} {h : ℕ}

def AntipodeFree (A : Finset ℂ) : Prop := ∀ x ∈ A, -x ∉ A

theorem General.antipodeFree (hg : General (insert 0 A)) (hu : ∀ x ∈ A, ‖x‖ = 1) :
    AntipodeFree A := by
  intro x hx hn
  have hnz := unit_ne (hu _ hx)
  have hne : x ≠ -x := fun h => hnz (neg_eq_self.mp h.symm)
  apply hg 0 (mem_insert_self ..) x (mem_insert_of_mem hx) (-x) (mem_insert_of_mem hn)
    hnz.symm (neg_ne_zero.mpr hnz).symm hne
  rw [collinear_iff_code hnz.symm (neg_ne_zero.mpr hnz).symm, sub_zero, sub_zero, code_neg]

theorem AntipodeFree.card_le (ha : AntipodeFree A) (hs : A ⊆ S)
    (hc : ∀ x ∈ S, -x ∈ S) : 2 * A.card ≤ S.card := by
  have hd : Disjoint A (A.image (-·)) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
    exact ha y hy hx
  have he := card_le_card (union_subset hs (show A.image (-·) ⊆ S from
    image_subset_iff.mpr fun _ hm => hc _ (hs hm)))
  rwa [card_union_of_disjoint hd, card_image_of_injective _ neg_injective, ← two_mul] at he

theorem AntipodeFree.squares_card (ha : AntipodeFree A) (hs : B ⊆ A) :
    (B.image (· ^ 2)).card = B.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right
    (fun h => ha _ (hs hy) (h ▸ hs hx))

theorem codes_centre (hu : ∀ x ∈ A, ‖x‖ = 1) :
    codes (insert 0 A) = codes A ∪ A.image (· ^ 2) := by
  apply Subset.antisymm
  · intro d hd
    obtain ⟨x, hx, y, hy, hn, rfl⟩ := mem_codes.mp hd
    rcases mem_insert.mp hx with rfl | hx
    · have hm := (mem_insert.mp hy).resolve_left hn.symm
      rw [zero_sub, code_neg, code_unit (hu _ hm)]
      exact mem_union_right _ (mem_image_of_mem _ hm)
    rcases mem_insert.mp hy with rfl | hy
    · rw [sub_zero, code_unit (hu _ hx)]
      exact mem_union_right _ (mem_image_of_mem _ hx)
    exact mem_union_left _ (code_sub_mem hx hy hn)
  · refine union_subset (codes_mono (subset_insert ..)) (image_subset_iff.mpr ?_)
    intro x hx
    have ht := code_sub_mem (mem_insert_of_mem hx) (mem_insert_self 0 A) (unit_ne (hu _ hx))
    rwa [sub_zero, code_unit (hu _ hx)] at ht

theorem radial_bound (ha : AntipodeFree A) (hu : ∀ x ∈ A, ‖x‖ = 1) (hs : B ⊆ A)
    (hd : Disjoint (codes A) (B.image (· ^ 2))) :
    (codes A).card + B.card ≤ (codes (insert 0 A)).card := by
  rw [codes_centre hu, ← ha.squares_card hs, ← card_union_of_disjoint hd]
  exact card_le_card (union_subset_union (Subset.refl _) (image_mono _ hs))

theorem OneLayer.odd (hc : OneLayer A h) (h0 : 0 < h) (ha : AntipodeFree A) : Odd h := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hl := ha.card_le hc.sub (by
    intro x hx
    rwa [mem_roots h0, he.neg_pow, ← mem_roots h0])
  rw [card_roots h0] at hl
  have := hc.dense
  omega

theorem TwoLayers.odd (hc : TwoLayers A h g) (h0 : 0 < h) (hg : g ≠ 0)
    (ha : AntipodeFree A) : Odd h := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hl := ha.card_le hc.sub (by
    intro x hx
    rwa [mem_union, mem_roots h0, mem_layer h0 hg, he.neg_pow,
      ← mem_roots h0, ← mem_layer h0 hg, ← mem_union])
  rw [card_union_of_disjoint (roots_disjoint_layer h0 hg hc.nontrivial),
    card_roots h0, card_layer h0 hg] at hl
  have := hc.dense
  omega

theorem squares_subset_roots (h0 : 0 < h) (hs : B ⊆ roots h) :
    B.image (· ^ 2) ⊆ roots h := by
  refine image_subset_iff.mpr fun x hx => ?_
  rw [pow_two]
  exact mul_mem_roots h0 (hs hx) (hs hx)

theorem OneLayer.large (hc : OneLayer A h) (h0 : 0 < h) (ha : AntipodeFree A)
    (hu : ∀ x ∈ A, ‖x‖ = 1) : 2 * A.card ≤ (codes (insert 0 A)).card := by
  have ho := hc.odd h0 ha
  have hd := roots_disjoint_layer h0 (by norm_num : (-1 : ℂ) ≠ 0)
    (by rw [ho.neg_one_pow]; norm_num)
  have he := radial_bound ha hu (Subset.refl A) (by
    rw [hc.dirs]; exact hd.symm.mono_right (squares_subset_roots h0 hc.sub))
  rw [hc.card h0] at he
  have := hc.size h0
  omega

theorem TwoLayers.phase (hc : TwoLayers A h g) (h0 : 0 < h) (ha : AntipodeFree A)
    (hu : ∀ x ∈ A, ‖x‖ = 1) (hm : (codes (insert 0 A)).card < 2 * A.card) :
    (g ^ h) ^ 2 = -1 := by
  have hg := unit_ne (hu _ hc.mem)
  have ho := hc.odd h0 hg ha
  by_contra hbad
  have hminus : g ^ h ≠ -1 := by
    intro he
    exact hc.square (by rw [he]; norm_num)
  have hd : Disjoint (roots h) (codes A) := by
    rw [hc.dirs, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨roots_disjoint_layer h0 (by norm_num) (by rw [ho.neg_one_pow]; norm_num),
      roots_disjoint_layer h0 (neg_ne_zero.mpr hg) ?_⟩,
      roots_disjoint_layer h0 (neg_ne_zero.mpr (pow_ne_zero 2 hg)) ?_⟩
    · rw [ne_eq, ho.neg_pow, neg_eq_iff_eq_neg]
      exact hminus
    · rw [ne_eq, ho.neg_pow, neg_eq_iff_eq_neg, ← pow_mul, mul_comm 2, pow_mul]
      exact hbad
  have hl := radial_bound ha hu (inter_subset_left (s₁ := A) (s₂ := roots h))
    (hd.symm.mono_right (squares_subset_roots h0 inter_subset_right))
  have hs : A ⊆ (A ∩ roots h) ∪ layer h g := by
    intro x hx
    exact (mem_union.mp (hc.sub hx)).elim
      (fun ht => mem_union_left _ (mem_inter.mpr ⟨hx, ht⟩)) (mem_union_right _)
  have ht := (card_le_card hs).trans (card_union_le _ _)
  rw [card_layer h0 hg] at ht
  rw [hc.card] at hl
  have := hc.size h0 hg
  omega

theorem TwoLayers.card_centre (hc : TwoLayers A h g) (ho : Odd h)
    (hu : ∀ x ∈ A, ‖x‖ = 1) (he : (g ^ h) ^ 2 = -1) :
    (codes (insert 0 A)).card = 3 * h := by
  have h0 := ho.pos
  have hg := unit_ne (hu _ hc.mem)
  have hs : A.image (· ^ 2) ⊆ codes A := by
    rw [hc.dirs]
    refine image_subset_iff.mpr fun x hx => ?_
    rcases mem_union.mp (hc.sub hx) with h1 | h2
    · apply mem_union_right
      rw [mem_layer h0 (neg_ne_zero.mpr (pow_ne_zero 2 hg)), ho.neg_pow,
        ← pow_mul, ← pow_mul, mul_comm 2 h, pow_mul, pow_mul,
        (mem_roots h0).mp h1, he, neg_neg, one_pow]
    · apply mem_union_left
      apply mem_union_left
      rw [mem_layer h0 (by norm_num : (-1 : ℂ) ≠ 0), ho.neg_one_pow,
        ← pow_mul, mul_comm 2 h, pow_mul, (mem_layer h0 hg).mp h2, he]
  rw [codes_centre hu, union_eq_left.mpr hs, hc.card]

theorem TwoLayers.model_rotation (hc : TwoLayers A h g) (ho : Odd h)
    (hg : g ≠ 0) (he : (g ^ h) ^ 2 = -1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ A, c * x ∈ rim h := by
  have h0 := ho.pos
  have hsq : (g ^ h) ^ 2 = (I ^ h) ^ 2 := he.trans (rot_sq ho).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · refine ⟨1, norm_one, fun x hx => ?_⟩
    rw [one_mul, mem_rim h0]
    exact (mem_union.mp (hc.sub hx)).imp (mem_roots h0).mp
      (fun ht => ((mem_layer h0 hg).mp ht).trans h)
  · refine ⟨I, norm_I, fun x hx => ?_⟩
    rw [mem_rim h0, mul_pow]
    rcases mem_union.mp (hc.sub hx) with h1 | h2
    · exact Or.inr (by rw [(mem_roots h0).mp h1, mul_one])
    · exact Or.inl (by rw [(mem_layer h0 hg).mp h2, h, mul_neg, ← pow_two, rot_sq ho, neg_neg])

/-- Exact inverse theorem when the unique off-circle point is known to be
the centre. The point 1 is a harmless normalization by a rotation. -/
theorem centred_structure (hu : ∀ x ∈ A, ‖x‖ = 1) (h1 : 1 ∈ A)
    (hg : General (insert 0 A)) (hn : productThreshold ≤ A.card)
    (hm : 50 * (codes (insert 0 A)).card ≤ 81 * A.card) :
    ∃ h : ℕ, Odd h ∧ A.card ≤ 2 * h ∧ (codes (insert 0 A)).card = 3 * h ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ A, c * x ∈ rim h := by
  have ha := hg.antipodeFree hu
  have hp := card_pos.mpr (show A.Nonempty from ⟨1, h1⟩)
  have hle := card_le_card (codes_mono (subset_insert 0 A))
  obtain ⟨h, h0, hc | ⟨g, hc⟩⟩ := circle_structure hu h1 hn (by omega)
  · have := hc.large h0 ha hu
    omega
  · have hne := unit_ne (hu _ hc.mem)
    have ho := hc.odd h0 hne ha
    have he := hc.phase h0 ha hu (by omega)
    exact ⟨h, ho, hc.size h0 hne, hc.card_centre ho hu he, hc.model_rotation ho hne he⟩

end Directions
