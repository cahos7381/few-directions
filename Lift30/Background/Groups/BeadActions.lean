module

public import Lift30.Background.Groups.BeadRatio

/-!
# The two commuting involutions on the space of choices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
def half (δ : ℂ) (d : ℕ) := δ ^ ((d+1)/2)

theorem half_sq (ho : Odd d) (hg : IsPrimitiveRoot δ d) : (half δ d)^2=δ := by
  rw [half,←pow_mul,show (d+1)/2*2=d+1 by rw [Nat.odd_iff] at ho;omega,
    pow_succ,hg.pow_eq_one,one_mul]

theorem half_pow (hg : IsPrimitiveRoot δ d) : (half δ d)^d=1 := by
  rw [half,←pow_mul,mul_comm,pow_mul,hg.pow_eq_one,one_pow]

theorem mirror_pair (f : Pair S r d δ) : Pair (shift (half δ d) S⁻¹) r d δ := by
  have hx := sub_roots f.pos f.hp (dvd_mul_left ..)
    ((mem_roots f.pos).mpr (half_pow f.step))
  apply (pair_iff f.width f.depth f.odd f.step).mpr
  refine ⟨scale_border (inverse_border f.border) hx,?_⟩
  rw [scale_pair (inverse_pair f) hx,half_sq f.odd f.step,mul_inv_cancel₀
    (f.step.ne_zero f.pos.ne'),pair_comm]

theorem choices_half (hg : IsPrimitiveRoot δ d) (S) :
    choices (shift (half δ d) S) d=choices S d := by
  ext x
  simp only [choices_mem,mem_shift]
  constructor
  · rintro ⟨⟨_,⟨z,hz,rfl⟩,rfl⟩,h⟩
    rw [mul_pow,half_pow hg,one_mul] at h ⊢
    exact ⟨⟨z,hz,rfl⟩,h⟩
  rintro ⟨⟨z,hz,rfl⟩,h⟩
  exact ⟨⟨_,⟨_,hz,rfl⟩,by rw [mul_pow,half_pow hg,one_mul]⟩,h⟩

theorem choices_inv (S d) : choices S⁻¹ d=(choices S d)⁻¹ := by
  ext x
  simp only [mem_inv',choices_mem,inv_pow,inv_eq_one,ne_eq]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,inv_pow ..⟩
  rintro ⟨y,hy,he⟩
  exact ⟨y⁻¹,by rwa [inv_inv],by rw [inv_pow,he,inv_inv]⟩

theorem choices_neg (S) (ho : Odd d) : choices (-S) d= -(choices S d) := by
  ext x
  simp only [mem_neg',choices_mem,neg_sq]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,ho.neg_pow _⟩
  rintro ⟨y,hy,he⟩
  exact ⟨-y,by rwa [neg_neg],by rw [ho.neg_pow,he,neg_neg]⟩

theorem flip_neg (U : Finset ℂ) : (-U)⁻¹= -U⁻¹ := by
  ext x
  rw [mem_inv',mem_neg',mem_neg',mem_inv',inv_neg]

end Turn.Neck

end Directions
