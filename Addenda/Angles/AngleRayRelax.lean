module

public import Addenda.Angles.AngleRayPeriod

/-!
# A weak model can be required to differ from a prescribed rational point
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

variable {f : Fin (n+1) → ℝ} {z p : Fin (n+1) → ℤ} {M N : ℕ}

def relax (x y : ι → ℝ) : Prop :=
  ∀ i j k l (t : ℤ), |t|≤2 → x i+x j≤x k+x l+t → y i+y j≤y k+y l+t

theorem compatible.relax (h : compatible f z) (hz : 0<z 0) :
    relax f (fractions (z 0).toNat (readout z)) := by
  have hn : 0<(z 0:ℝ) := by exact_mod_cast hz
  intro i j k l t ht he
  have hv := h _ (comparison_mem (i:=i) (j:=j) (k':=k) (l:=l) ht)
  rw [comparison_read,comparison_read] at hv
  simp only [scale_get,scale_zero,read_get,mul_one] at hv
  have hh := hv (by linarith)
  change _ ≤ _ + (t:ℝ)*(z 0:ℝ) at hh
  simp only [fractions,show ((z 0).toNat:ℝ)=(z 0:ℝ) by exact_mod_cast (Int.toNat_of_nonneg hz.le)]
  rw [←add_div,←add_div,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  exact hh

def testRow (i : Fin (n+1)) (a b : ℤ) : Fin (n+1) → ℤ := Pi.single i a - Pi.single (0 : Fin (n+1)) b

theorem test_read (i : Fin (n+1)) (a b : ℤ) (x : Fin (n+1) → ℝ) :
    up (testRow i a b) ⬝ᵥ x=(a:ℝ)*x i-(b:ℝ)*x 0 := by
  rw [testRow,up_sub,up_coord,up_coord,sub_dotProduct,single_dotProduct,single_dotProduct]

def weakGrid (a : ι) (f : ι → ℝ) (N : ℕ) (v : ι → ℤ) :=
  0<N ∧ v a=0 ∧ relax f (fractions N v)

theorem constrained (hf : normalized 0 f) (i : Fin (n+1)) (hi : i≠0)
    (a b : ℤ) (hp : 0<(a:ℝ)*f i-b) :
    ∃ N : ℕ,N≤2^n ∧ ∃ v,weakGrid 0 f N v ∧ 0<(a:ℝ)*fractions N v i-b := by
  have hh : 0<up (testRow i a b) ⬝ᵥ scaleVec f := by
    rw [test_read,scale_zero,scaleVec,ite_eq_right hi,hf.1,sub_zero,mul_one]
    exact hp
  obtain ⟨z,hz,hb,hv,hr⟩ := direction hf hh
  have hn : 0<(z 0:ℝ) := by exact_mod_cast hz
  have he : ((z 0).toNat:ℤ)≤2^n := by rwa [Int.toNat_of_nonneg hz.le]
  refine ⟨(z 0).toNat,by exact_mod_cast he,readout z,⟨by omega,by simp [readout],hr.relax hz⟩,?_⟩
  rw [test_read] at hv
  rw [fractions,readout,ite_eq_right hi,show ((z 0).toNat:ℝ)=(z 0:ℝ) by
    exact_mod_cast (Int.toNat_of_nonneg hz.le)]
  rw [sub_pos,←mul_div_assoc,lt_div_iff₀ hn]
  exact sub_pos.mp hv

end AngleRay

end Directions
