/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuFive
public import Lift30.Torsion.FuGalois

/-!
# Two Galois orbits of the five projective classes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

/-- Allow a common field automorphism in addition to complex
projectivities. Only its action on a finite cyclotomic field matters. -/
def Semilinear (A B : Finset ℂ) : Prop :=
  ∃ σ : ℂ ≃+* ℂ, Projective (A.image σ) B

theorem map_model (σ : ℂ ≃+* ℂ) (w : ℂ) (i : Fin 5) :
    (model w i).image σ = model (σ w) i := by
  simp [model,image_image,Function.comp_def]

theorem map_primitive (hw : IsPrimitiveRoot w 60) (σ : ℂ ≃+* ℂ) :
    IsPrimitiveRoot (σ w) 60 := by
  refine ⟨by rw [← map_pow,hw.pow_eq_one,map_one],?_⟩
  intro n hn
  apply hw.dvd_of_pow_eq_one n
  exact σ.injective (by rwa [map_pow,map_one])

theorem thirtieth (hw : IsPrimitiveRoot w 60) : model w i ⊆ roots 30 ↔ i = 0 := by
  refine ⟨?_,fun e => e ▸ primary_roots hw⟩
  intro h
  by_contra hn
  rw [phase_model hw hn] at h
  have hn' : (w^phase i)^1 ∈ model (w^phase i) 1 := mem_image_of_mem _ (by decide : 1 ∈ labels 1)
  have hp := (mem_roots (by decide : 0 < 30)).mp (h hn')
  rw [pow_one] at hp
  exact (hw.pow_of_coprime _ (phase_coprime i)).pow_ne_one_of_pos_of_lt
    (by decide) (by decide) hp

theorem Rotated.subgroup (hr : Rotated A B) (hb : 1 ∈ B) (ha : A ⊆ roots h)
    (hh : 0 < h) : B ⊆ roots h := by
  obtain ⟨u,hu,rfl⟩ := hr
  obtain ⟨z,hz,he⟩ := mem_image.mp hb
  have he' : u = z⁻¹ := by
    have hn := unit_ne (roots_unit hh (ha hz))
    apply mul_right_cancel₀ hn
    rw [he,inv_mul_cancel₀ hn]
  exact image_subset_iff.mpr (fun _ hx => mul_mem_roots hh
    (by rw [he']; exact inv_root hh (ha hz)) (ha hx))

theorem projective_order (hw : IsPrimitiveRoot w 60) (hu : IsPrimitiveRoot u 60)
    (he : Projective (model w i) (model u j)) : i = 0 ↔ j = 0 := by
  obtain ⟨he,F,hf,hg⟩ := he
  have hr : Rotated (model w i) (model u j) := by
    by_cases hm : F.Mixed
    · exact mixed_rotation (by decide) (model_roots hw i) (model_roots hu j)
        (model_card hw i) he hf hm hg
    exact monomial_rotation (fun _ hx => unit_ne (roots_unit (by decide) (model_roots hw i hx)))
      (fun _ hx => model_inv hw hx) he hf hm hg
  rw [← thirtieth hw, ← thirtieth hu]
  exact ⟨fun h => hr.subgroup (model_one u j) h (by decide),
    fun h => hr.symm.subgroup (model_one w i) h (by decide)⟩

theorem move_second (hw : IsPrimitiveRoot w 60) (hi : i ≠ 0) :
    ∃ σ : ℂ ≃+* ℂ, (model w 1).image σ = model w i := by
  obtain ⟨σ,hσ⟩ := power_galois (by decide) (phase_coprime i)
  have hx := (mem_roots (by decide : 0 < 60)).mpr hw.pow_eq_one
  exact ⟨σ,by rw [map_model,hσ _ hx,← phase_model hw hi]⟩

theorem semilinear_iff (hw : IsPrimitiveRoot w 60) :
    Semilinear (model w i) (model w j) ↔ (i = 0 ↔ j = 0) := by
  constructor
  · rintro ⟨σ,h⟩
    rw [map_model] at h
    exact projective_order (map_primitive hw σ) hw h
  intro he
  by_cases hi : i = 0
  · have hj := he.mp hi
    subst i j
    exact ⟨RingEquiv.refl ℂ,by simpa using (projective_iff (i := 0) (j := 0) hw).mpr rfl⟩
  obtain ⟨σ,hσ⟩ := move_second hw hi
  obtain ⟨τ,hτ⟩ := move_second hw (mt he.mpr hi)
  refine ⟨σ.symm.trans τ,?_⟩
  rw [← hσ,image_image]
  have he' : ((⇑(σ.symm.trans τ)) ∘ ⇑σ) = ⇑τ := by
    funext x
    simp
  rw [he',hτ]
  exact (projective_iff hw).mpr rfl

/-- The five ordinary classes split into one singleton and one
four-element orbit under simultaneous Galois conjugation. -/
theorem two_orbits (hw : IsPrimitiveRoot w 60) :
    (¬ Semilinear (model w 0) (model w 1)) ∧
    ∀ A, Extremal A →
      (Semilinear A (model w 0) ∨ Semilinear A (model w 1)) := by
  refine ⟨by rw [semilinear_iff hw]; decide,?_⟩
  intro A hA
  obtain ⟨i,t,⟨h,hh,ht⟩,rfl⟩ := (extremal_iff hw).mp hA
  have hn := unit_ne (roots_unit hh ((mem_roots hh).mpr ht))
  have hr (σ : ℂ ≃+* ℂ) : Rotated (((model w i).image (t*·)).image σ) ((model w i).image σ) := by
    apply Rotated.symm
    exact ⟨σ t,by simpa using hn,by simp [image_image,Function.comp_def]⟩
  by_cases hi : i = 0
  · have hs : Semilinear (model w i) (model w 0) := (semilinear_iff hw).mpr (by simp [hi])
    obtain ⟨σ,hσ⟩ := hs
    exact Or.inl ⟨σ,(hr σ).follow hσ⟩
  obtain ⟨σ,hσ⟩ := (semilinear_iff (i := i) (j := 1) hw).mpr (by simp [hi])
  exact Or.inr ⟨σ,(hr σ).follow hσ⟩

end Directions.BandGap.Lift.Fu
