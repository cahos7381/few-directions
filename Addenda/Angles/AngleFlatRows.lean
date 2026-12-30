module

public import Addenda.Angles.AngleFlatSolve

/-!
# The coefficient normals of equality constraints after deletion of the anchor
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {n m r d N M : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {p q z : Fin n → ℤ} {s : Finset (Fin n)} {i j : Fin n}
  {P : Finset (Fin n → ℤ)} {x y : Fin n → ℝ}
variable {i₁ i₂ i₃ i₄ : Fin (n+1)} {t : ℤ}
  {f g : Fin (n+1) → ℝ} {u v w : Fin (n+1) → ℤ}

def coeff (i j k l : Fin (n+1)) := comparison i j k l 0 ∘ Fin.succ

def normals (f : Fin (n+1) → ℝ) :=
  ((rows n).image (fun r => r ∘ Fin.succ)).filter fun p =>
    ∃ i j k l, ∃ t : ℤ,|t|≤2 ∧ f i+f j=f k+f l+t ∧ coeff i j k l=p

theorem coeff_mem (ht : |t|≤2) (he : f i₁+f i₂=f i₃+f i₄+t) :
    coeff i₁ i₂ i₃ i₄∈normals f := by
  apply mem_filter.mpr
  exact ⟨mem_image.mpr ⟨_,comparison_mem (t:=0) (by decide),rfl⟩,_,_,_,_,t,ht,he,rfl⟩

theorem normal_band (hp : p∈normals f) : band p := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
  exact (mem_filter.mp hq).2

theorem tail_dot (p : Fin (n+1) → ℤ) (f : Fin (n+1) → ℝ) (hf : f 0=0) :
    up (p ∘ Fin.succ) ⬝ᵥ (f ∘ Fin.succ) = up p ⬝ᵥ f := by
  simp only [dotProduct]
  rw [Fin.sum_univ_succ (f:=fun i => up p i * f i),hf,mul_zero,zero_add]
  rfl

theorem coeff_real (hf : f 0=0) (i j k l : Fin (n+1)) :
    up (coeff i j k l) ⬝ᵥ (f ∘ Fin.succ)=f k+f l-f i-f j := by
  have hv (i) : atPoint f i=f i := by by_cases h : i=0 <;> simp [atPoint,h,hf]
  rw [coeff,tail_dot _ _ hf]
  simp only [comparison,up_add,up_sub,up_coord,add_dotProduct,sub_dotProduct,
    single_dotProduct,loc_at,hv,Int.cast_zero]
  ring

theorem coeff_int (hu : u 0=0) (i j k l : Fin (n+1)) :
    up (coeff i j k l) ⬝ᵥ up (u ∘ Fin.succ)=(rise u i j k l:ℝ) := by
  change up (coeff i j k l) ⬝ᵥ (up u ∘ Fin.succ)=_
  rw [coeff_real (by simp [up,hu])]
  simp [up,rise]

end AngleFlat

end Directions
