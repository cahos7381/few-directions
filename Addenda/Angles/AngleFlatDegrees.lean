module

public import Addenda.Angles.AngleFlatDimension

/-!
# Degrees of freedom and the denominator bound after imposing all ties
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

def degrees (f : Fin (n+1) → ℝ) := Module.finrank ℝ (directions (normals f))

theorem degrees_eq (f : Fin (n+1) → ℝ) : degrees f=n-rank (normals f) :=
  kernel_dimension _

theorem degrees_rank (f : Fin (n+1) → ℝ) : degrees f+rank (normals f)=n :=
  by rw [degrees_eq,Nat.sub_add_cancel (rank_le _)]

theorem period_degrees (hf : f 0=0) : period 0 f * 2^degrees f ≤ 2^n := by
  apply le_trans (Nat.mul_le_mul_right _ (period_power hf))
  rw [←pow_add,Nat.add_comm,degrees_rank]

theorem direction_of_change (hf : f 0=0) (hg : g 0=0) (hh : comparisons f g) :
    (f ∘ Fin.succ)-(g ∘ Fin.succ)∈directions (normals f) := by
  intro p hp
  obtain ⟨i,j,k,l,t,ht,he,rfl⟩ := (mem_filter.mp hp).2
  have h₁ := (hh i j k l t ht).mp he.le
  have h₂ := mt (hh.lt i j k l t ht).mpr he.not_lt
  rw [dotProduct_sub,coeff_real hf,coeff_real hg]
  linarith

theorem mobile_degrees (hf : AngleGrid.normalized 0 f) (hh : mobile 0 f) :
    0<degrees f := by
  obtain ⟨g,hg,hc,hn⟩ := hh
  have ht := direction_of_change hf.1 hg.1 hc
  let v : directions (normals f) := ⟨_,ht⟩
  have hv : v≠0 := by
    intro h
    have he : f ∘ Fin.succ=g ∘ Fin.succ := sub_eq_zero.mp (congrArg Subtype.val h)
    apply hn
    ext i
    cases i using Fin.cases with
    | zero => rw [hf.1,hg.1]
    | succ j => exact (congrFun he j).symm
  have _ : Nontrivial (directions (normals f)) := ⟨v,0,hv⟩
  exact Module.finrank_pos

theorem mobile_power (hf : AngleGrid.normalized 0 f) (hh : mobile 0 f) :
    2*period 0 f ≤ 2^n := by
  have ht := Nat.pow_le_pow_right (n:=2) (by decide) (mobile_degrees hf hh)
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ ht).trans (period_degrees hf.1)

end AngleFlat

end Directions
