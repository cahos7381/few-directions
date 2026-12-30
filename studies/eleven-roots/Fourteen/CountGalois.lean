/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CountRel

/-!
# Which field conjugations act on one fixed model
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion Chord

namespace Count

variable {gal : Bool} {i : Fin 5} {S : Finset ℕ} {w : ℂ} {k : ℕ} {σ : ℂ ≃+* ℂ}

theorem exponent (hw : IsPrimitiveRoot w 60) (hg : gal=true ∨ σ=RingEquiv.refl ℂ) :
    ∃ k : ℕ, k<60 ∧ k.Coprime 60 ∧ (gal=true ∨ k=1) ∧ σ w = w^k := by
  rcases hg with h|rfl
  · have hw' := map_primitive hw σ
    obtain ⟨k,hk,he⟩ := hw.eq_pow_of_pow_eq_one hw'.pow_eq_one
    exact ⟨k,hk,(hw.pow_iff_coprime (by decide) k).mp (he.symm ▸ hw'),Or.inl h,he.symm⟩
  exact ⟨1,by decide,by decide,Or.inr rfl,by simp⟩

theorem lift_exponent (hw : IsPrimitiveRoot w 60) (hk : k ∈ powers gal i) :
    ∃ σ : ℂ ≃+* ℂ, (gal=true ∨ σ=RingEquiv.refl ℂ) ∧ σ w = w^k := by
  obtain ⟨_,hp,_,h|rfl⟩ := (powers_iff gal i k).mp hk
  · obtain ⟨σ,hσ⟩ := power_galois (by decide) hp
    exact ⟨σ,Or.inl h,hσ w ((mem_roots (by decide)).mpr hw.pow_eq_one)⟩
  exact ⟨RingEquiv.refl ℂ,Or.inr rfl,by simp⟩

theorem rotate_sub (hs : S ⊆ labels i) (hk : k<60) (hp : k.Coprime 60) :
    S.image (rotate i k) ⊆ labels (target13 i k) :=
  image_subset_iff.mpr fun n h => (flag_table i ⟨k,hk⟩ hp).1 n (hs h)

theorem rotate_eq (hw : IsPrimitiveRoot w 60) (he : σ w = w^k) (i : Fin 5) (n : ℕ) :
    w^(turn13 i k)*σ (w^n) = w^(rotate i k n) := by
  rw [rotate,map_pow,he,phase_power hw,pow_add,pow_mul]

theorem rotate_marks (hw : IsPrimitiveRoot w 60) (he : σ w = w^k) (i : Fin 5) (S : Finset ℕ) :
    ((marks w S).image σ).image (w^(turn13 i k)*·) = marks w (S.image (rotate i k)) := by
  simp only [marks,image_image]
  exact image_congr (fun n _ => rotate_eq hw he i n)

theorem rotate_card (hw : IsPrimitiveRoot w 60) (hs : S ⊆ labels i) (hk : k < 60)
    (hp : k.Coprime 60) (he : σ w = w^k) : (S.image (rotate i k)).card = S.card := by
  have hz := pow_ne_zero (turn13 i k) (hw.ne_zero (by decide))
  rw [←marks_card hw (rotate_sub hs hk hp),←rotate_marks hw he,
    card_image_of_injective _ (mul_right_injective₀ hz),
    card_image_of_injective _ σ.injective,marks_card hw hs]

theorem rotate_piece (hw : IsPrimitiveRoot w 60) (hk : k<60) (hp : k.Coprime 60)
    (he : σ w = w^k) (i : Fin 5) (S : Finset ℕ) :
    Projective ((piece w i S).image σ) (piece w (target13 i k) (S.image (rotate i k))) := by
  have hz := pow_ne_zero (turn13 i k) (hw.ne_zero (by decide))
  have h₁ : (labels i).image (rotate i k) = labels (target13 i k) := by
    apply eq_of_subset_of_card_le (rotate_sub Subset.rfl hk hp)
    rw [rotate_card hw Subset.rfl hk hp he,labels_length,labels_length]
  have h₂ := rotate_marks hw he i (labels i)
  rw [h₁] at h₂
  refine Rotated.projective ⟨_,hz,?_⟩
  unfold piece
  rw [image_sdiff _ _ σ.injective,image_sdiff _ _ (mul_right_injective₀ hz),
    rotate_marks hw he]
  exact congrArg (fun X => X \ marks w (S.image (rotate i k))) h₂

end Count

end Fourteen
