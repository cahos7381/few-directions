module

public import Directions.Occupancy.Orthogonal

/-!
# The affine symmetries of dense subconfigurations

For h odd, the 2h symmetries consist of h rotations z ↦ c z, c ∈ H,
and h reflections z ↦ c conj z, c ∈ iH. They act freely and transitively
on the rim. Any affine equivalence between two dense deletions extends to
one of these symmetries.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Symmetry

variable {h : ℕ} {P S D E : Finset ℂ} {c x : ℂ} {F G : PlaneMap}

open scoped Classical in
def motions (h : ℕ) : Finset PlaneMap :=
  (roots h).image rotation ∪ (layer h I).image reflection

theorem mem_motions :
    F ∈ motions h ↔ (∃ c ∈ roots h, rotation c = F) ∨
      (∃ c ∈ layer h I, reflection c = F) := by
  classical
  simp only [motions, mem_union, mem_image]

theorem root_rotation (h0 : 0 < h) (hc : c ∈ roots h) (hx : x ∈ rim h) :
    rotation c x ∈ rim h := by
  rw [rotation_apply (unit_ne (roots_unit h0 hc)), mem_rim h0, mul_pow, (mem_roots h0).mp hc,
    one_mul]
  exact (mem_rim h0).mp hx

theorem layer_reflection (h0 : 0 < h) (hc : c ∈ layer h I) (hx : x ∈ rim h) :
    reflection c x ∈ rim h := by
  have hu : ‖I ^ h‖ = 1 := by rw [norm_pow, norm_I, one_pow]
  rw [reflection_apply (unit_ne (layer_unit h0 norm_I hc)), mem_rim h0, mul_pow,
    (mem_layer h0 I_ne_zero).mp hc, ← map_pow]
  rcases (mem_rim h0).mp hx with he | he
  · exact Or.inr (by rw [he, map_one, mul_one])
  · exact Or.inl (by rw [he, unit_conj hu])

theorem motion_zero (h0 : 0 < h) (hm : F ∈ motions h) : F 0 = 0 := by
  rcases mem_motions.mp hm with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · rw [rotation_apply (unit_ne (roots_unit h0 hc)), mul_zero]
  · rw [reflection_apply (unit_ne (layer_unit h0 norm_I hc)), map_zero, mul_zero]

theorem motion_rim (h0 : 0 < h) (hm : F ∈ motions h) : (rim h).image F = rim h := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
    (card_image_of_injective _ F.injective).ge
  intro t ht
  rcases mem_motions.mp hm with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · exact root_rotation h0 hc ht
  · exact layer_reflection h0 hc ht

theorem motion_model (h0 : 0 < h) (hm : F ∈ motions h) : (model h).image F = model h := by
  rw [model, image_insert, motion_zero h0 hm, motion_rim h0 hm]

theorem rotation_rigid (ho : Odd h) (hc : c ≠ 0)
    (hx : ∃ x ∈ S, x ∈ roots h) (hy : ∃ y ∈ S, y ∈ layer h I)
    (hf : S.image (rotation c) ⊆ rim h) : c ∈ roots h := by
  have h0 := ho.pos
  obtain ⟨x, hx, he⟩ := hx
  obtain ⟨y, hy, hg⟩ := hy
  have ha := (mem_rim h0).mp (hf (mem_image_of_mem _ hx))
  have hb := (mem_rim h0).mp (hf (mem_image_of_mem _ hy))
  rw [rotation_apply hc, mul_pow, (mem_roots h0).mp he, mul_one] at ha
  rw [rotation_apply hc, mul_pow, (mem_layer h0 I_ne_zero).mp hg] at hb
  apply (mem_roots h0).mpr
  rcases ha with ha | ha
  · exact ha
  rw [ha, ← sq, rot_sq ho] at hb
  exact False.elim (hb.elim (by norm_num) (rot_ne_neg_one ho).symm)

theorem reflection_rigid (ho : Odd h) (hc : c ≠ 0)
    (hx : ∃ x ∈ S, x ∈ roots h) (hy : ∃ y ∈ S, y ∈ layer h I)
    (hf : S.image (reflection c) ⊆ rim h) : c ∈ layer h I := by
  have h0 := ho.pos
  obtain ⟨x, hx, he⟩ := hx
  obtain ⟨y, hy, hg⟩ := hy
  have ha := (mem_rim h0).mp (hf (mem_image_of_mem _ hx))
  have hb := (mem_rim h0).mp (hf (mem_image_of_mem _ hy))
  rw [reflection_apply hc, mul_pow, ← map_pow, (mem_roots h0).mp he, map_one, mul_one] at ha
  rw [reflection_apply hc, mul_pow, ← map_pow, (mem_layer h0 I_ne_zero).mp hg, map_pow,
    conj_I, ho.neg_pow] at hb
  apply (mem_layer h0 I_ne_zero).mpr
  rcases ha with ha | ha
  · rw [ha, one_mul] at hb
    exact False.elim (hb.elim
      (fun he => rot_ne_neg_one ho (neg_eq_iff_eq_neg.mp he))
      (fun he => pow_ne_zero _ I_ne_zero (neg_eq_self.mp he)))
  exact ha

theorem dense_rigidity (ho : Odd h) (hc : 5 ≤ S.card) (hl : h < S.card)
    (hs : S ⊆ rim h) (hf : F 0 = 0) (ht : S.image F ⊆ rim h) : F ∈ motions h := by
  have h0 := ho.pos
  have hx : ∃ x ∈ S, x ∈ roots h := by
    by_contra! hn
    have he : S ⊆ layer h I := fun t ht => (mem_union.mp (hs ht)).resolve_left (hn _ ht)
    exact hl.not_ge ((card_le_card he).trans_eq (card_layer h0 I_ne_zero))
  have hy : ∃ y ∈ S, y ∈ layer h I := by
    by_contra! hn
    have he : S ⊆ roots h := fun t ht => (mem_union.mp (hs ht)).resolve_right (hn _ ht)
    exact hl.not_ge ((card_le_card he).trans_eq (card_roots h0))
  have hn : F 1 ≠ 0 := hf ▸ F.injective.ne one_ne_zero
  apply mem_motions.mpr
  rcases orthogonal F hf hc (fun _ hm => rim_unit h0 (hs hm))
      (fun _ hm => rim_unit h0 (ht (mem_image_of_mem _ hm))) with he | he
  · exact Or.inl ⟨_, rotation_rigid ho hn hx hy (by rwa [← he]), he.symm⟩
  · exact Or.inr ⟨_, reflection_rigid ho hn hx hy (by rwa [← he]), he.symm⟩

theorem mem_iff (hh : 3 ≤ h) (ho : Odd h) :
    F ∈ motions h ↔ F 0 = 0 ∧ (rim h).image F = rim h := by
  constructor
  · exact fun hm => ⟨motion_zero ho.pos hm, motion_rim ho.pos hm⟩
  rintro ⟨hf, hr⟩
  apply dense_rigidity ho _ _ (Subset.refl _) hf hr.subset <;> rw [card_rim ho.pos ho] <;> omega

theorem trans_mem (hh : 3 ≤ h) (ho : Odd h) (hf : F ∈ motions h) (hg : G ∈ motions h) :
    F.trans G ∈ motions h := by
  apply (mem_iff hh ho).mpr
  change G (F 0) = 0 ∧ (rim h).image (G ∘ F) = rim h
  rw [motion_zero ho.pos hf, motion_zero ho.pos hg, ← image_image,
    motion_rim ho.pos hf, motion_rim ho.pos hg]
  exact ⟨rfl, rfl⟩

theorem symm_mem (hh : 3 ≤ h) (ho : Odd h) (hf : F ∈ motions h) : F.symm ∈ motions h := by
  apply (mem_iff hh ho).mpr
  exact ⟨F.symm_apply_eq.mpr (motion_zero ho.pos hf).symm, by
    have ha := image_affine_symm F (rim h)
    rwa [motion_rim ho.pos hf] at ha⟩

theorem rotation_inj (h0 : 0 < h) : Set.InjOn rotation (roots h) := by
  intro x hx y hy he
  have he' := congrArg (fun F : PlaneMap => F 1) he
  simpa only [rotation_apply (unit_ne (roots_unit h0 hx)),
    rotation_apply (unit_ne (roots_unit h0 hy)), mul_one] using he'

theorem reflection_inj (h0 : 0 < h) : Set.InjOn reflection (layer h I) := by
  intro x hx y hy he
  have he' := congrArg (fun F : PlaneMap => F 1) he
  simpa only [reflection_apply (unit_ne (layer_unit h0 norm_I hx)),
    reflection_apply (unit_ne (layer_unit h0 norm_I hy)), map_one, mul_one] using he'

open scoped Classical in
theorem disjoint_images (ho : Odd h) :
    Disjoint ((roots h).image rotation) ((layer h I).image reflection) := by
  refine disjoint_left.mpr fun F hX hY => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
  obtain ⟨y, hy, he⟩ := mem_image.mp hY
  have he' := congrArg (fun F : PlaneMap => F 1) he
  simp only [rotation_apply (unit_ne (roots_unit ho.pos hx)),
    reflection_apply (unit_ne (layer_unit ho.pos norm_I hy)), map_one, mul_one] at he'
  exact disjoint_left.mp (roots_disjoint_layer ho.pos I_ne_zero (rot_ne_one ho)) hx (he' ▸ hy)

theorem card_motions (ho : Odd h) : (motions h).card = 2 * h := by
  classical
  rw [motions, card_union_of_disjoint (disjoint_images ho), card_image_of_injOn (rotation_inj ho.pos),
    card_image_of_injOn (reflection_inj ho.pos), card_roots ho.pos, card_layer ho.pos I_ne_zero, two_mul]

end Symmetry
end Directions
