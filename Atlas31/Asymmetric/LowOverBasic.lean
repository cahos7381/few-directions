/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowOverRoots
public import Atlas31.Asymmetric.LowArms
public import Atlas31.Assembly.AtlasFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ShortAsym

open Arithmetic Complex

variable {K : IntermediateField ℚ ℝ} {S : Finset ℂ} {a t q : ℝ}

private theorem scale_over {x : ℂ} (ha : a ∈ K) (hx : PointOver K x) :
    PointOver K (a • x) := by
  rw [PointOver,smul_re,smul_im,smul_eq_mul,smul_eq_mul]
  exact ⟨K.mul_mem ha hx.1,K.mul_mem ha hx.2⟩

private theorem over_arms (h₁ : 1 ∈ S) (hi : -I ∈ S) :
    Over K (arms t S) ↔ t ∈ K ∧ ∀ x ∈ S, PointOver K x := by
  have hm {x : ℂ} (hx : x ∈ S) : x ∈ arms t S := mem_arms.mpr (Or.inr (Or.inl hx))
  rw [over_frame (mem_arms.mpr (Or.inl rfl)) (hm h₁) (Or.inr (hm hi))]
  constructor
  · intro h
    have hx := h ((-t) • (1:ℂ)) (mem_arms.mpr (Or.inr (Or.inr ⟨_,h₁,rfl⟩)))
    exact ⟨by simpa using K.neg_mem hx.1,fun _ hx => h _ (hm hx)⟩
  rintro ⟨ht,h⟩ x hx
  rcases mem_arms.mp hx with rfl|hx|⟨y,hy,rfl⟩
  · simp [PointOver]
  · exact h _ hx
  exact scale_over (K.neg_mem ht) (h _ hy)

theorem over_triangle : Over K (triangle t) ↔ t ∈ K := by
  rw [triangle,over_arms (by simp [tri]) (by simp [tri])]
  refine ⟨And.left,fun ht => ⟨ht,?_⟩⟩
  intro z hz
  simp only [tri,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl <;> simp [PointOver,K.sub_mem ht K.one_mem]

theorem over_spike : Over K (spike t) ↔ t ∈ K := by
  rw [spike,over_arms (by simp [thorn]) (by simp [thorn])]
  refine ⟨And.left,fun ht => ⟨ht,?_⟩⟩
  intro z hz
  simp only [thorn,mem_insert,mem_singleton] at hz
  have hh : t+2 ∈ K := K.add_mem ht (by norm_num)
  rcases hz with rfl|rfl|rfl|rfl <;> simp [PointOver,ht,hh]

theorem over_pentagram : Over K (pentagram a) ↔ a ∈ K := by
  rw [pentagram,over_arms (by simp [pent]) (by simp [pent])]
  refine ⟨fun h => by simpa using K.sub_mem h.1 K.one_mem,
    fun ha => ⟨K.add_mem ha K.one_mem,?_⟩⟩
  intro z hz
  simp only [pent,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp [PointOver,ha]

open Tripod

theorem over_tripod : Over K (shape q t) ↔ q ∈ K ∧ t ∈ K := by
  have hm {x : ℂ} (hx : x ∈ axes) : x ∈ shape q t :=
    mem_shape.mpr (Or.inr ⟨_,hx,1,coeff_one,(one_smul _ _).symm⟩)
  rw [over_frame shape_zero (hm axes_one) (Or.inr (hm axes_negI))]
  constructor
  · intro h
    have hc (x : ℝ) (hx : x ∈ coeffs q t) : x ∈ K := by
      simpa using (h (x • (1:ℂ)) (mem_shape.mpr (Or.inr ⟨1,axes_one,x,hx,rfl⟩))).1
    have hh := hc (-t) (mem_coeffs.mpr (Or.inr (Or.inr (Or.inl rfl))))
    exact ⟨hc _ coeff_q,by simpa using K.neg_mem hh⟩
  rintro ⟨hq,ht⟩ z hz
  rcases mem_shape.mp hz with rfl|⟨x,hx,b,hb,rfl⟩
  · simp [PointOver]
  apply scale_over
  · rcases mem_coeffs.mp hb with rfl|rfl|rfl|rfl
    · exact K.one_mem
    · exact hq
    · exact K.neg_mem ht
    exact K.neg_mem (K.mul_mem ht hq)
  rcases axes_cases hx with rfl|rfl|rfl <;> simp [PointOver]

end ShortAsym

end Directions.Critical
