/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.FanAlternating

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

variable {P : Finset ℂ} (C : ScaledFan P) {i j : ℤ} {a b t : ℝ}

theorem p_ne (i : ℤ) : C.p i ≠ 0 := smul_ne_zero (C.mpos i).ne' (C.ne _)

theorem p_turn (i : ℤ) : C.p (i+C.s) = -C.p i := by
  unfold p m
  rw [C.turn,C.u_turn,C.v_turn,min_comm,smul_neg]

theorem p_order (h : i < j) (h' : j < i+C.s) : 0 < det (C.p i) (C.p j) := by
  unfold p
  rw [det_smul_left,det_smul_right]
  exact mul_pos (C.mpos _) (mul_pos (C.mpos _) (C.order _ _ h h'))

theorem A_count (i : ℤ) : (C.A i).card = (C.R i).card :=
  card_image_of_injective _ (fun _ _ h => (div_left_inj₀ (C.upos i).ne').mp h)

theorem A_one (i : ℤ) : 1 ∈ C.A i :=
  mem_image.mpr ⟨_,C.umem _,div_self (C.upos i).ne'⟩

theorem A_least (ha : a ∈ C.A i) : 1 ≤ a := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  rw [one_le_div (C.upos _)]
  by_contra! h
  have hi := idx_incr hb h
  unfold u at hi
  rw [value_idx (C.rcard _)] at hi
  omega

theorem A_pos (ha : a ∈ C.A i) : 0 < a := zero_lt_one.trans_le (C.A_least ha)

theorem A_ne (ha : a ∈ C.A i) : a • C.p i ≠ 0 :=
  smul_ne_zero (C.A_pos ha).ne' (C.p_ne _)

theorem forward (i : ℤ) (a : ℝ) :
    C.front i • (a • C.p i) = (a * C.u i) • C.e i := by
  unfold p
  rw [smul_smul,smul_smul,mul_comm (C.front i),mul_assoc,C.front_mul]

theorem reverse (i : ℤ) (a : ℝ) :
    -(C.back i • (a • C.p i)) = (a * C.v i) • (-C.e i) := by
  unfold p
  rw [smul_smul,smul_smul,mul_comm (C.back i),mul_assoc,C.back_mul,smul_neg]

theorem front_mem (ha : a ∈ C.A i) : C.front i • (a • C.p i) ∈ P := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  rw [C.forward,div_mul_cancel₀ _ (C.upos _).ne']
  exact radii_mem (C.ne _) hb

theorem back_mem (ha : a ∈ C.A i) : -(C.back i • (a • C.p i)) ∈ P := by
  rw [← C.A_turn i] at ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  rw [C.reverse,C.u_turn,div_mul_cancel₀ _ (C.vpos _).ne']
  rw [C.R_turn] at hb
  exact radii_mem (neg_ne_zero.mpr (C.ne _)) hb

theorem along (i : ℤ) : code (C.p i) ∈ codes P := by
  have h := C.front_mem (C.A_one i)
  rw [one_smul] at h
  refine mem_codes.mpr ⟨_,h,0,C.bal.mem,smul_ne_zero (C.front_pos i).ne' (C.p_ne _),?_⟩
  rw [sub_zero,code_smul _ (C.front_pos _).ne']

theorem actual (ht : C.T = 1) (i : ℤ) : radii P (C.p i) = C.A i := by
  have he : C.front i = 1 := by
    rcases C.orient i with h|h
    · exact h.1
    exact h.1.trans ht
  ext x
  rw [mem_radii (C.p_ne i)]
  constructor
  · rintro ⟨hx,hm⟩
    have h := C.forward i x
    rw [he,one_smul] at h
    rw [h] at hm
    exact mem_image.mpr ⟨_,(mem_radii (C.ne _)).mpr ⟨mul_pos hx (C.upos _),hm⟩,
      mul_div_cancel_right₀ _ (C.upos _).ne'⟩
  intro hx
  have h := C.front_mem hx
  rw [he,one_smul] at h
  exact ⟨C.A_pos hx,h⟩

end ScaledFan

end Directions.Critical
