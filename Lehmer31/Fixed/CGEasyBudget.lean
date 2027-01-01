/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Fixed.CGEasyBox

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Accumulating the boundaries of a fixed finite affine family. -/

namespace ComplexGap

namespace Easy

variable {ι : Type*} {S : Finset (ℂ × ℂ)} {n d p : ℕ}

def act (z : ℂ × ℂ) (x : ℂ) := z.1*x+z.2

def Witness (S : Finset (ℂ × ℂ)) : Prop :=
  ∃ H : ℕ, 1≤H ∧ ∀ n : ℕ, 2≤n →
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ n≤A.card ∧ A.card≤(n+1)^H ∧
      (S.biUnion fun z => A.image (act z)).card ≤ A.card + H*A.card/n

theorem excess_union (s : Finset ι) (F : ι → Finset ℂ) (A : Finset ℂ) {m : ℕ}
    (h : ∀ i∈s, n*(F i \ A).card ≤ m) :
    n*((s.biUnion F) \ A).card ≤ s.card*m := by
  have hs : (s.biUnion F) \ A ⊆ s.biUnion (fun i => F i \ A) := by
    intro x hx
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hx,hv⟩⟩
  calc
    _ ≤ n * ∑ i∈s, (F i \ A).card := Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)
    _ = ∑ i∈s, n * (F i \ A).card := by rw [mul_sum]
    _ ≤ ∑ _i∈s, m := sum_le_sum h
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem finish (h : ∀ n : ℕ, 2≤n → ∃ A : Finset ℂ,
    0∈A ∧ 1∈A ∧ n ≤ A.card ∧ A.card ≤ d*n^p ∧
      ∀ z∈S, n * (A.image (act z) \ A).card ≤ d*A.card) : Witness S := by
  let H := d+p+S.card*d+1
  refine ⟨H,by unfold H;omega,?_⟩
  intro n hn
  obtain ⟨A,h₀,h₁,hl,hu,hb⟩ := h n hn
  refine ⟨A,h₀,h₁,hl,?_,?_⟩
  · calc
      _ ≤ d*n^p := hu
      _ ≤ (n+1)^d * (n+1)^p := Nat.mul_le_mul
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)
      _ = (n+1)^(d+p) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold H;omega)
  let X := S.biUnion fun z => A.image (act z)
  have hv : (X \ A).card ≤ H*A.card/n := by
    rw [Nat.le_div_iff_mul_le (show 0<n by omega),mul_comm]
    calc
      _ ≤ S.card*(d*A.card) := excess_union S (fun z => A.image (act z)) A hb
      _ = S.card*d*A.card := by rw [mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold H;omega)
  have hw := card_sdiff_add_card_inter X A
  have hi : (X ∩ A).card ≤ A.card := card_le_card inter_subset_right
  change X.card ≤ A.card + H*A.card/n
  omega

theorem commuting (hc : ∀ z∈S, ∀ w∈S, z.1*w.2+z.2 = w.1*z.2+w.2) : Witness S := by
  have hg : ∀ z∈S, ∀ w∈S, Function.Commute (act z) (act w) := by
    intro z hz w hw x
    unfold act
    rw [mul_add,mul_add,←mul_assoc,←mul_assoc,mul_comm z.1 w.1,add_assoc,add_assoc,hc z hz w hw]
  apply finish (d:=1) (p:=S.card+1)
  intro n hn
  simpa only [one_mul] using box act S hn hg

end Easy

end ComplexGap

end Directions.Critical
