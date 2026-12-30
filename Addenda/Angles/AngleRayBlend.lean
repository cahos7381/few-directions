module

public import Addenda.Angles.AngleRayIndex

/-!
# Any interior point of a segment to a weak model restores strict order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleRay

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}
open AngleGrid

variable {a : ι} {f g h : ι → ℝ} {c : ℝ}

def blend (c : ℝ) (f g : ι → ℝ) (i : ι) := (1-c)*f i+c*g i

theorem reflect_eq (h : comparisons f g) : comparisons g f :=
  fun i j k l t ht => (h i j k l t ht).symm

theorem compose_eq (h₁ : comparisons f g) (h₂ : comparisons g h) : comparisons f h :=
  fun i j k l t ht => (h₁ i j k l t ht).trans (h₂ i j k l t ht)

theorem relaxed (h : comparisons f g) : relax f g :=
  fun i j k l t ht => (h i j k l t ht).mp

theorem relax.join (h₁ : comparisons f g) (h₂ : relax g h) : relax f h :=
  fun i j k l t ht ha => h₂ i j k l t ht ((h₁ i j k l t ht).mp ha)

theorem blend_same (hc : 0≤c) (hl : c<1) (hr : relax f g) : comparisons f (blend c f g) := by
  have ha : 0<1-c := by linarith
  intro i j k l t ht
  unfold blend
  constructor
  · intro hf
    have hg := hr i j k l t ht hf
    linarith [mul_le_mul_of_nonneg_left hf ha.le,mul_le_mul_of_nonneg_left hg hc]
  intro hh
  by_contra! hf
  have hg := hr k l i j (-t) (by rwa [abs_neg]) (by rw [Int.cast_neg];linarith)
  rw [Int.cast_neg] at hg
  linarith [mul_lt_mul_of_pos_left hf ha,mul_le_mul_of_nonneg_left hg hc]

theorem blend_ne (hc : 0<c) (he : g≠f) : blend c f g≠f := by
  intro hh
  apply he
  ext i
  have h := congrFun hh i
  rw [blend] at h
  apply mul_left_cancel₀ hc.ne'
  linarith

theorem blend_model (hf : normalized a f) (hg : g a=0) (hc : 0≤c) (hl : c<1)
    (hr : relax f g) :
    normalized a (blend c f g) ∧ comparisons f (blend c f g) := by
  have h := blend_same hc hl hr
  exact ⟨h.normal hf (by simp [blend,hf.1,hg]),h⟩

end AngleRay

end Directions
