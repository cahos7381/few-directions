module

public import Directions.Occupancy.Roots

/-!
# No three collinear points and the exact directions of the model
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P Q : Finset ℂ} {h : ℕ} {x y z : ℂ}

theorem General.mono (hQ : General Q) (hs : P ⊆ Q) : General P :=
  fun x hx y hy z hz => hQ x (hs hx) y (hs hy) z (hs hz)

theorem radial_eq_chord_iff (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : y ≠ x) :
    code (0 - x) = code (y - x) ↔ y = -x := by
  rw [zero_sub, code_neg, code_unit hx, code_chord hy hx hne, pow_two, ← neg_mul,
    mul_left_inj' (unit_ne hx), ← neg_eq_iff_eq_neg, eq_comm]

theorem general_insert_zero (hu : ∀ z ∈ P, ‖z‖ = 1)
    (ha : ∀ z ∈ P, -z ∉ P) : General (insert 0 P) := by
  intro x hx y hy z hz hxy hxz hyz
  rw [collinear_iff_code hxy hxz]
  rcases mem_insert.mp hx with rfl | hx
  · have hy := (mem_insert.mp hy).resolve_left hxy.symm
    have hz := (mem_insert.mp hz).resolve_left hxz.symm
    rw [sub_zero, sub_zero, code_unit (hu _ hy), code_unit (hu _ hz),
      sq_eq_sq_iff_eq_or_eq_neg]
    exact not_or.mpr ⟨hyz, fun h => ha _ hz (h ▸ hy)⟩
  rcases mem_insert.mp hy with rfl | hy
  · have hz := (mem_insert.mp hz).resolve_left hyz.symm
    rw [radial_eq_chord_iff (hu _ hx) (hu _ hz) hxz.symm]
    exact fun h => ha _ hx (h ▸ hz)
  rcases mem_insert.mp hz with rfl | hz
  · rw [eq_comm, radial_eq_chord_iff (hu _ hx) (hu _ hy) hxy.symm]
    exact fun h => ha _ hx (h ▸ hy)
  rw [code_chord (hu _ hy) (hu _ hx) hxy.symm, code_chord (hu _ hz) (hu _ hx) hxz.symm,
    neg_inj, mul_left_inj' (unit_ne (hu _ hx))]
  exact hyz

theorem general_model (hh : 0 < h) (ho : Odd h) : General (model h) :=
  general_insert_zero (fun _ => rim_unit hh) (fun _ => rim_no_opposite hh ho)

theorem radial_mem (hh : 0 < h) (ho : Odd h) (hx : x ∈ rim h) :
    code x ∈ palette h := by
  rw [code_unit (rim_unit hh hx), mem_palette hh ho, ← pow_mul, mul_comm 2 h, pow_mul]
  left
  rcases (mem_rim hh).mp hx with he | he
  · exact Or.inl (by rw [he, one_pow])
  · exact Or.inr (by rw [he, rot_sq ho])

theorem chord_mem (hh : 0 < h) (ho : Odd h) (hx : x ∈ rim h) (hy : y ∈ rim h)
    (hne : x ≠ y) : code (x - y) ∈ palette h := by
  rw [code_chord (rim_unit hh hx) (rim_unit hh hy) hne, mem_palette hh ho, ho.neg_pow, mul_pow]
  rcases (mem_rim hh).mp hx with he | he <;> rcases (mem_rim hh).mp hy with hf | hf <;>
    simp only [he, hf, one_mul, mul_one, one_pow, ← pow_two, rot_sq ho, neg_neg, true_or, or_true]

theorem codes_model_subset (hh : 0 < h) (ho : Odd h) : codes (model h) ⊆ palette h := by
  intro d hd
  obtain ⟨x, hx, y, hy, hne, rfl⟩ := mem_codes.mp hd
  rcases mem_insert.mp hx with rfl | hx
  · rw [zero_sub, code_neg]
    exact radial_mem hh ho ((mem_insert.mp hy).resolve_left hne.symm)
  rcases mem_insert.mp hy with rfl | hy
  · rw [sub_zero]
    exact radial_mem hh ho hx
  exact chord_mem hh ho hx hy hne

theorem mem_rim_left (hx : x ∈ roots h) : x ∈ rim h := mem_union_left _ hx

theorem mem_rim_right (hx : x ∈ roots h) : I * x ∈ rim h :=
  mem_union_right _ (mem_image_of_mem _ hx)

theorem chord_in_codes (hh : 0 < h) (hx : x ∈ rim h) (hy : y ∈ rim h) (hne : x ≠ y) :
    -(x * y) ∈ codes (rim h) := by
  rw [← code_chord (rim_unit hh hx) (rim_unit hh hy) hne]
  exact code_sub_mem hx hy hne

theorem palette_subset_codes (hh : 3 ≤ h) (ho : Odd h) : palette h ⊆ codes (rim h) := by
  have h0 : 0 < h := by omega
  intro d hd
  rcases mem_union.mp hd with hd | hd
  · rcases mem_union.mp hd with hd | hd
    · obtain ⟨u, hu, v, hv, hne, rfl⟩ := exists_pair hh hd
      have hs := chord_in_codes h0 (mem_rim_right hu) (mem_rim_right hv)
        ((mul_right_injective₀ I_ne_zero).ne hne)
      rwa [mul_mul_mul_comm, ← pow_two, I_sq, neg_one_mul, neg_neg] at hs
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
      obtain ⟨u, hu, v, hv, hne, rfl⟩ := exists_pair hh hw
      rw [neg_one_mul]
      exact chord_in_codes h0 (mem_rim_left hu) (mem_rim_left hv) hne
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
    have hn : 1 ≠ I * w := by
      intro he
      have hs : 1 ∈ layer h I := mem_image.mpr ⟨w, hw, he.symm⟩
      exact disjoint_left.mp (roots_disjoint_layer h0 I_ne_zero (rot_ne_one ho))
        (one_mem_roots h0) hs
    have hs := chord_in_codes h0 (mem_rim_left (one_mem_roots h0)) (mem_rim_right hw) hn
    rwa [one_mul, ← neg_mul] at hs

theorem codes_rim (hh : 3 ≤ h) (ho : Odd h) : codes (rim h) = palette h := by
  refine Subset.antisymm ?_ (palette_subset_codes hh ho)
  exact (codes_mono (subset_insert _ _)).trans (codes_model_subset (by omega) ho)

theorem codes_model (hh : 3 ≤ h) (ho : Odd h) : codes (model h) = palette h := by
  refine Subset.antisymm (codes_model_subset (by omega) ho) ?_
  exact (palette_subset_codes hh ho).trans (codes_mono (subset_insert _ _))

theorem card_lines_model (hh : 3 ≤ h) (ho : Odd h) : (lines (model h)).card = 3 * h := by
  rw [card_lines, codes_model hh ho, card_palette (by omega) ho]

end Directions
