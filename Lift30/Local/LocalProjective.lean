/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalCoordinates

/-!
# Elementary projective coordinates and field embeddings
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.BandGap.Lift.Projective

variable {K E : Type*} [Field K] [Field E]
    {x y z : K × K} {a b : K}

def cross (x y : K × K) : K := x.1*y.2-x.2*y.1

theorem cross_self (x : K × K) : cross x x = 0 := by unfold cross;ring

theorem cross_swap (x y : K × K) : cross x y = - cross y x := by unfold cross;ring

theorem cross_zero (y : K × K) : cross 0 y = 0 := by simp [cross]

theorem cross_sub (x y z : K × K) : cross (x-y) z = cross x z-cross y z := by
  simp only [cross,Prod.fst_sub,Prod.snd_sub]
  ring

theorem cross_smul (x y : K × K) (a b : K) :
    cross (a • x) (b • y) = a*b*cross x y := by
  simp only [cross,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem cross_smul_left (x y : K × K) (a : K) :
    cross (a • x) y = a*cross x y := by simpa using cross_smul x y a 1

theorem cross_smul_right (x y : K × K) (b : K) :
    cross x (b • y) = b*cross x y := by simpa using cross_smul x y 1 b

theorem nonzero_of_cross (h : cross x y ≠ 0) : x ≠ 0 :=
  fun he => h (he.symm ▸ cross_zero y)

theorem Ray.refl (x : K × K) : Ray x x := ⟨1,one_ne_zero,(one_smul K x).symm⟩

theorem Ray.symm (h : Ray x y) : Ray y x := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c⁻¹,inv_ne_zero hc,(inv_smul_smul₀ hc _).symm⟩

theorem Ray.trans (h : Ray x y) (h' : Ray y z) : Ray x z := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨a*b,mul_ne_zero ha hb,(mul_smul _ _ _).symm⟩

theorem Ray.nonzero (h : Ray x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨c,hc,rfl⟩ := h
  exact smul_ne_zero hc hy

theorem Ray.parallel (h : Ray x y) : cross x y = 0 := by
  obtain ⟨c,_,rfl⟩ := h
  rw [cross_smul_left,cross_self,mul_zero]

theorem Ray.independent {x' y' : K × K} (h : Ray x x') (h' : Ray y y')
    (he : cross x' y' ≠ 0) : cross x y ≠ 0 := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨d,hd,rfl⟩ := h'
  rw [cross_smul]
  exact mul_ne_zero (mul_ne_zero hc hd) he

theorem ray_of_cross (hx : x ≠ 0) (hy : y ≠ 0) (h : cross x y = 0) : Ray x y := by
  have ex : ∃ c : K, x = c • y := by
    have he := sub_eq_zero.mp h
    by_cases h₁ : y.1 = 0
    · have h₂ : y.2 ≠ 0 := fun h => hy (Prod.ext h₁ h)
      refine ⟨x.2/y.2,Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst,smul_eq_mul,h₁,mul_zero]
        exact (mul_eq_zero.mp (by rw [he,h₁,mul_zero] : x.1*y.2 = 0)).resolve_right h₂
      simp only [Prod.smul_snd,smul_eq_mul,div_mul_cancel₀ _ h₂]
    refine ⟨x.1/y.1,Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst,smul_eq_mul,div_mul_cancel₀ _ h₁]
    simp only [Prod.smul_snd,smul_eq_mul,div_mul_eq_mul_div,he,mul_div_cancel_right₀ _ h₁]
  obtain ⟨c,rfl⟩ := ex
  exact ⟨c,fun h => hx (by rw [h,zero_smul]),rfl⟩

def image (φ : K →+* E) (x : K × K) := (φ x.1,φ x.2)

theorem image_injective (φ : K →+* E) : Function.Injective (image φ) :=
  fun _ _ h => Prod.ext (φ.injective (congrArg Prod.fst h)) (φ.injective (congrArg Prod.snd h))

theorem image_zero (φ : K →+* E) : image φ 0 = 0 := by simp [image]

theorem image_add (φ : K →+* E) (x y : K × K) :
    image φ (x+y) = image φ x+image φ y := by ext <;> simp [image]

theorem image_sub (φ : K →+* E) (x y : K × K) :
    image φ (x-y) = image φ x-image φ y := by ext <;> simp [image]

theorem image_smul (φ : K →+* E) (a : K) (x : K × K) :
    image φ (a • x) = φ a • image φ x := by ext <;> simp [image]

theorem image_cross (φ : K →+* E) (x y : K × K) :
    cross (image φ x) (image φ y) = φ (cross x y) := by simp [cross,image]

theorem image_ne (φ : K →+* E) : image φ x ≠ 0 ↔ x ≠ 0 := by
  rw [← image_zero φ,ne_eq,ne_eq,(image_injective φ).eq_iff]

theorem Ray.map (h : Ray x y) (φ : K →+* E) : Ray (image φ x) (image φ y) := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨_,(map_ne_zero_iff φ φ.injective).mpr hc,image_smul ..⟩

theorem ray_of_image (φ : K →+* E) (h : Ray (image φ x) (image φ y)) : Ray x y := by
  by_cases hy : y = 0
  · subst y
    rw [image_zero] at h
    obtain ⟨c,_,he⟩ := h
    rw [smul_zero,← image_zero φ] at he
    rw [image_injective φ he]
    exact .refl _
  refine ray_of_cross ((image_ne φ).mp (h.nonzero ((image_ne φ).mpr hy))) hy ?_
  have he := h.parallel
  rw [image_cross,map_eq_zero_iff φ φ.injective] at he
  exact he

end Directions.BandGap.Lift.Projective
