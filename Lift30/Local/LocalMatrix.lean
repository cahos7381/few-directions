/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalProjective
/-!
# Coordinates of invertible changes of frame
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.BandGap.Lift.Projective

variable {K E : Type*} [Field K] [Field E]

def unitMatrix : Matrix K := ⟨((1,0),(0,1)),by simp⟩

def determinant (m : Matrix K) := m.val.1.1*m.val.2.2-m.val.1.2*m.val.2.1

theorem determinant_ne (m : Matrix K) : determinant m ≠ 0 := m.property

theorem act_zero (m : Matrix K) : act m 0 = 0 := by simp [act]

theorem act_add (m : Matrix K) (x y : K × K) : act m (x+y) = act m x+act m y := by
  ext <;> simp [act] <;> ring

theorem act_sub (m : Matrix K) (x y : K × K) : act m (x-y) = act m x-act m y := by
  ext <;> simp [act] <;> ring

theorem act_smul (m : Matrix K) (a : K) (x : K × K) :
    act m (a • x) = a • act m x := by
  ext <;> simp [act] <;> ring

theorem cross_act (m : Matrix K) (x y : K × K) :
    cross (act m x) (act m y) = determinant m * cross x y := by
  simp only [act,cross,determinant]
  ring

theorem act_injective (m : Matrix K) : Function.Injective (act m) := by
  intro x y he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [act] at h₁ h₂
  apply Prod.ext
  · apply mul_left_cancel₀ (determinant_ne m)
    unfold determinant
    linear_combination m.val.2.2*h₁ - m.val.1.2*h₂
  apply mul_left_cancel₀ (determinant_ne m)
  unfold determinant
  linear_combination m.val.1.1*h₂ - m.val.2.1*h₁

theorem act_ne (m : Matrix K) (x : K × K) : act m x ≠ 0 ↔ x ≠ 0 := by
  rw [← act_zero m,ne_eq,ne_eq,(act_injective m).eq_iff,act_zero]

theorem Ray.transform {x y : K × K} (h : Ray x y) (m : Matrix K) :
    Ray (act m x) (act m y) := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c,hc,act_smul ..⟩

def extend (φ : K →+* E) (m : Matrix K) : Matrix E :=
  ⟨(image φ m.val.1,image φ m.val.2),by
    simpa only [image,map_mul,map_sub] using
      (map_ne_zero_iff φ φ.injective).mpr m.property⟩

theorem act_extend (φ : K →+* E) (m : Matrix K) (x : K × K) :
    act (extend φ m) (image φ x) = image φ (act m x) := by
  simp [extend,act,image]

def shear (s : K) : Matrix K := ⟨((1,0),(-s,1)),by simp⟩

theorem act_shear (s : K) (x : K × K) : act (shear s) x = (x.1,x.2-s*x.1) := by
  ext <;> simp [act,shear]
  ring

def slope (t : K) : K × K := (1,t)

theorem cross_slope (s t : K) : cross (slope s) (slope t) = t-s := by
  simp [cross,slope]

theorem shear_slope (s t : K) : act (shear s) (slope t) = slope (t-s) := by
  rw [act_shear]
  simp [slope]

/-- Descend a scalar relation for a family using one nonzero vector. -/
theorem descend {I : Type*} {x y : I → K × K} (φ : K →+* E)
    {a : E} (ha : a ≠ 0) (he : ∀ i, image φ (x i) = a • image φ (y i))
    {i : I} (hi : y i ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ j, x j = c • y j := by
  obtain ⟨c,hc,hc'⟩ := ray_of_image φ (show Ray (image φ (x i)) (image φ (y i)) from
    ⟨a,ha,he i⟩)
  have h₀ := he i
  rw [hc',image_smul] at h₀
  have h₁ : φ c = a := smul_left_injective E ((image_ne φ).mpr hi) h₀
  refine ⟨c,hc,fun j => image_injective φ ?_⟩
  rw [he,image_smul,h₁]

end Directions.BandGap.Lift.Projective
