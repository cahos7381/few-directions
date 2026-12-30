/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuFlags

/-!
# Seven semilinear classes of thirteen-point domains
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

variable {a b : Fin 4}

theorem Projective.map (he : Projective A B) (σ : ℂ ≃+* ℂ) :
    Projective (A.image σ) (B.image σ) := by
  obtain ⟨hc,F,hf,h⟩ := he
  refine ⟨by rw [card_image_of_injective _ σ.injective,card_image_of_injective _ σ.injective,hc],
    ⟨σ F.a,σ F.b,σ F.c,σ F.d⟩,?_,?_⟩
  · exact (show σ F.a * σ F.d ≠ σ F.b * σ F.c by
      rw [← map_mul,← map_mul]
      exact σ.injective.ne hf)
  intro x hx
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy,he⟩ := h x hx'
  refine ⟨σ y,mem_image_of_mem _ hy,?_⟩
  simpa only [Form.Holds,map_mul,map_add] using congrArg σ (show (F.a*x+F.b)*y=F.c*x+F.d from he)

theorem conjugate_deletion (hw : IsPrimitiveRoot w 60) (σ : ℂ ≃+* ℂ) (k : Fin 60)
    (hk : k.val.Coprime 60) (he : σ w = w^k.val) (i : Fin 5) (a : Fin 4) :
    Projective ((deletion w i a).image σ)
      (deletion w (target13 i k.val) (slot13 i k.val a)) := by
  let z := w^turn13 i k.val
  have hz : z ≠ 0 := pow_ne_zero _ (hw.ne_zero (by decide))
  obtain ⟨hs,hp⟩ := flag_table i k hk
  have hm (n : ℕ) : z*(σ w)^n = w^((turn13 i k.val+k.val*n)%60) := by
    rw [he,phase_power hw,pow_add,pow_mul]
  have ht : (model (σ w) i).image (z*·) = model w (target13 i k.val) := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro x hx
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
      rw [hm]
      exact mem_image_of_mem _ (hs n hn)
    rw [card_image_of_injective _ (mul_right_injective₀ hz),
        model_card (map_primitive hw σ),model_card hw]
  have hr := rotated_erase hz (pin_model (σ w) i a)
  rw [ht,hm] at hr
  rw [deletion,image_erase σ.injective,map_model,map_pow]
  exact hr.follow ((deletion_block hw _ (hs _ (pin_mem i a))).mpr (hp a).1).symm

theorem class_invariant (hw : IsPrimitiveRoot w 60)
    (he : Semilinear (deletion w i a) (deletion w j b)) : class13 i a = class13 j b := by
  obtain ⟨σ,hσ⟩ := he
  have hw' := map_primitive hw σ
  obtain ⟨k,hk,he⟩ := hw.eq_pow_of_pow_eq_one hw'.pow_eq_one
  have hp := (hw.pow_iff_coprime (by decide) k).mp (he.symm ▸ hw')
  have ht := conjugate_deletion hw σ ⟨k,hk⟩ hp he.symm i a
  obtain ⟨hj,hb⟩ := (deletion_iff hw).mp (ht.symm.trans hσ)
  subst j b
  exact ((flag_table i ⟨k,hk⟩ hp).2 a).2

def sevenModel (w : ℂ) (r : Fin 7) :=
  deletion w (representative13 r).1 (representative13 r).2

theorem conjugate_repr (hw : IsPrimitiveRoot w 60) (i : Fin 5) (a : Fin 4) :
    Semilinear (deletion w i a) (sevenModel w (class13 i a)) := by
  obtain ⟨k,hk,he⟩ := reach13 i a
  obtain ⟨σ,hσ⟩ := power_galois (by decide) hk
  refine ⟨σ,?_⟩
  have hx := (mem_roots (by decide : 0 < 60)).mpr hw.pow_eq_one
  rw [sevenModel,← he]
  exact conjugate_deletion hw σ k hk (hσ _ hx) i a

/-- Seven classes of punctured configurations if field automorphisms
are permitted in addition to projectivities. -/
theorem seven_classes (hw : IsPrimitiveRoot w 60) :
    (∀ r, Admissible13 (sevenModel w r)) ∧
    (∀ r s, Semilinear (sevenModel w r) (sevenModel w s) ↔ r = s) ∧
    ∀ A, Admissible13 A → ∃! r, Semilinear A (sevenModel w r) := by
  have ht (r s) (he : Semilinear (sevenModel w r) (sevenModel w s)) : r = s := by
    have hh := class_invariant hw he
    rw [class_repr13,class_repr13] at hh
    exact hh
  refine ⟨fun r => deletion_admissible hw _ _,fun r s => ⟨ht r s,?_⟩,?_⟩
  · rintro rfl
    exact ⟨RingEquiv.refl ℂ,by simpa using Projective.refl (sevenModel w r)⟩
  intro A ha
  obtain ⟨i,a,he⟩ := ha.representative hw
  obtain ⟨σ,hσ⟩ := conjugate_repr hw i a
  refine ⟨class13 i a,⟨σ,(he.map σ).trans hσ⟩,?_⟩
  rintro r ⟨τ,hτ⟩
  have H := class_invariant hw (show Semilinear (deletion w i a) (sevenModel w r) from
    ⟨τ,(he.symm.map τ).trans hτ⟩)
  exact (H.trans (class_repr13 r)).symm

end Directions.BandGap.Lift.Fu
