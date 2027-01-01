/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Digits.Garsia

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

open Polynomial
open Boundary.Words
variable {q x y : ℝ} {H n i : ℕ}

namespace Alphabet
open Complex
variable {L : Type*} [Field L] [Algebra ℚ L] {a b α : L} {K m k : ℕ}

/-- A centred integer alphabet in the ambient field. -/
def box (K : ℕ) (α : L) : ℕ → Finset L
  | 0 => {0}
  | n+1 => (Icc (-(K:ℤ)) K).biUnion fun i =>
    (box K α n).image fun x => (i:L)+α*x

omit [Algebra ℚ L] in
theorem mem_box : a∈box K α (n+1) ↔
    ∃ i : ℤ, i∈Icc (-(K:ℤ)) K ∧ ∃ b∈box K α n, (i:L)+α*b=a := by
  simp only [box,mem_biUnion,mem_image]

omit [Algebra ℚ L] in
theorem box_mono (hk : K≤k) : box K α n ⊆ box k α n := by
  induction n with
  | zero => simp [box]
  | succ n ih =>
    intro a ha
    obtain ⟨i,hi,b,hb,rfl⟩ := mem_box.mp ha
    exact mem_box.mpr ⟨i,mem_Icc.mpr (by have := mem_Icc.mp hi;omega),b,ih hb,rfl⟩

omit [Algebra ℚ L] in
theorem box_join (ha : a∈box K α m) (hb : b∈box K α n) : a+α^m*b ∈ box K α (m+n) := by
  induction m generalizing a with
  | zero =>
    rw [box,mem_singleton] at ha
    simpa [ha] using hb
  | succ m ih =>
    obtain ⟨i,hi,a,ha',rfl⟩ := mem_box.mp ha
    rw [Nat.succ_add]
    exact mem_box.mpr ⟨i,hi,_,ih ha',by rw [pow_succ];ring⟩

omit [Algebra ℚ L] in
theorem box_sum (c : Fin m→ℤ) (hc : ∀ i, c i∈Icc (-(K:ℤ)) K) :
    (∑ i : Fin m, α^(i:ℕ)*(c i:L)) ∈ box K α m := by
  induction m with
  | zero => simp [box]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    refine mem_box.mpr ⟨_,hc 0,_,ih (fun i => c i.succ) (fun i => hc i.succ),?_⟩
    rw [Fin.val_zero,pow_zero,one_mul,Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Fin.val_succ,pow_succ]
    ring

def shift (K : ℕ) (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => K+q*shift K q n

omit [Algebra ℚ L] in
theorem box_image (φ : L →+* ℝ) :
    (box K α n).image (fun x => φ x+shift K (φ α) n)=digits (2*K+1) (φ α) n := by
  induction n with
  | zero => simp [box,digits,shift]
  | succ n ih =>
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨i,hi,b,hb,rfl⟩ := mem_box.mp ha
      have hh := mem_Icc.mp hi
      refine digit_mem.mpr ⟨(i+K).toNat,by omega,φ b+shift K (φ α) n,by
        rw [←ih];exact mem_image_of_mem _ hb,?_⟩
      rw [shift,map_add,map_mul,map_intCast]
      have he : ((i+K).toNat:ℝ)=(i:ℝ)+K := by
        exact_mod_cast (show ((i+K).toNat:ℤ)=i+K by omega)
      rw [he]
      ring
    intro hx
    obtain ⟨i,hi,y,hy,rfl⟩ := digit_mem.mp hx
    rw [←ih] at hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨_,mem_box.mpr ⟨(i:ℤ)-K,mem_Icc.mpr (by omega),b,hb,rfl⟩,?_⟩
    rw [shift,map_add,map_mul,map_intCast]
    push_cast
    ring

omit [Algebra ℚ L] in
theorem box_size (φ : L →+* ℝ) :
    (box K α n).card=(digits (2*K+1) (φ α) n).card := by
  rw [←box_image]
  exact (card_image_of_injective _ (fun _ _ he => φ.injective (add_right_cancel he))).symm

end Alphabet

end MeasureGrowth


end Directions.Critical
