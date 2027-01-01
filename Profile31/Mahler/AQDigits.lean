/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQVolume

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

namespace Height

open MeasureGrowth.Alphabet Complex
variable {L : Type*} [Field L] {α x' y' : L} {K k m a : ℕ}

def offset (K : ℕ) (q : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => K+q*offset K q n

theorem box_image_complex (φ : L →+* ℂ) :
    (box K α n).image (fun x => φ x+offset K (φ α) n)=digits (2*K+1) (φ α) n := by
  induction n with
  | zero => simp [box,digits,offset]
  | succ n ih =>
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨i,hi,b,hb,rfl⟩ := mem_box.mp ha
      have hh := mem_Icc.mp hi
      refine digit_mem.mpr ⟨(i+K).toNat,by omega,φ b+offset K (φ α) n,by
        rw [←ih];exact mem_image_of_mem _ hb,?_⟩
      rw [offset,map_add,map_mul,map_intCast]
      have he : ((i+K).toNat:ℂ)=(i:ℂ)+K := by
        exact_mod_cast (show ((i+K).toNat:ℤ)=i+K by omega)
      rw [he]
      ring
    intro hx
    obtain ⟨i,hi,y,hy,rfl⟩ := digit_mem.mp hx
    rw [←ih] at hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨_,mem_box.mpr ⟨(i:ℤ)-K,mem_Icc.mpr (by omega),b,hb,rfl⟩,?_⟩
    rw [offset,map_add,map_mul,map_intCast]
    push_cast
    ring

theorem box_size_complex (φ : L →+* ℂ) :
    (box K α n).card=(digits (2*K+1) (φ α) n).card := by
  rw [←box_image_complex]
  exact (card_image_of_injective _ (fun _ _ he => φ.injective (add_right_cancel he))).symm

theorem alphabet_mono (h : H≤K) : digits H q n ⊆ digits K q n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    intro x hx
    obtain ⟨i,hi,y,hy,rfl⟩ := digit_mem.mp hx
    exact digit_mem.mpr ⟨_,hi.trans_le h,_,ih hy,rfl⟩

theorem split_digits (hx : x∈digits H q (m+n)) :
    ∃ a∈digits H q m, ∃ b∈digits H q n, x=a+q^m*b := by
  induction m generalizing x with
  | zero =>
    rw [Nat.zero_add] at hx
    exact ⟨0,mem_singleton_self _,_,hx,by simp⟩
  | succ m ih =>
    rw [Nat.succ_add] at hx
    obtain ⟨i,hi,y,hy,rfl⟩ := digit_mem.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := ih hy
    exact ⟨_,digit_mem.mpr ⟨i,hi,a,ha,rfl⟩,b,hb,by rw [pow_succ];ring⟩

theorem digits_submul (H : ℕ) (q : ℂ) (m n : ℕ) :
    (digits H q (m+n)).card ≤ (digits H q m).card * (digits H q n).card := by
  let S := digits H q m ×ˢ digits H q n
  have hs : digits H q (m+n) ⊆ S.image (fun p => p.1+q^m*p.2) := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := split_digits hx
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_product ..).le)

theorem digits_repeat (H : ℕ) (q : ℂ) (m n : ℕ) :
    (digits H q (n*m)).card ≤ (digits H q n).card^m := by
  induction m with
  | zero => simp [digits]
  | succ m ih =>
    rw [Nat.mul_succ,pow_succ]
    exact (digits_submul _ _ _ _).trans (Nat.mul_le_mul_right _ ih)

theorem digits_multiple {M : ℝ} (hm : 0<m)
    (hn : M^(n*m) ≤ ((digits H q (n*m)).card:ℝ)) :
    M^n ≤ ((digits H q n).card:ℝ) := by
  by_contra! ht
  have hu : ((digits H q n).card:ℝ)^m < (M^n)^m :=
    pow_lt_pow_left₀ ht (by positivity) hm.ne'
  have hv : ((digits H q (n*m)).card:ℝ) ≤ ((digits H q n).card:ℝ)^m :=
    by exact_mod_cast digits_repeat H q m n
  rw [←pow_mul] at hu
  exact hu.not_ge (hn.trans hv)


end Height

end ComplexGap


end Directions.Critical
