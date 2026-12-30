module

public import Lift30.Background.Groups.SpanEnds

/-!
# An endpoint block and an oblique progression fill their complete mixed sum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Join

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Full
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {s z M L₀ : ℕ}

theorem slant_end (ha : 3≤a) (hs : s<E a+a) :
    ∃ i<a, ∃ j∈slant a, i+j=s := by
  by_cases h : E a≤s
  · have he : E a∈slant a :=
      mem_image.mpr ⟨a-1,mem_range.mpr (by omega),(sq _).symm⟩
    exact ⟨s-E a,by omega,_,he,by omega⟩
  let j := s/(a-1)
  have hj : j<a-1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<a-1)).mpr
    rw [←sq];exact Nat.lt_of_not_ge h
  have ht : j*(a-1)∈slant a := mem_image_of_mem _ (mem_range.mpr (by omega))
  refine ⟨s%(a-1),(Nat.mod_lt s (by omega : 0<a-1)).trans (by omega),_,ht,?_⟩
  rw [Nat.mul_comm j]
  exact Nat.mod_add_div ..

theorem slant_mid (ha : 3≤a) (hs : E a+a≤s) (hu : s<leftPos a b) :
    ∃ i∈frame a b, ∃ j∈slant a, i+j=s := by
  have hl := (end_length ha b).2.1
  let w := b*a+2*a-2-s
  let j := w%a
  let k := w/a
  have hj : j<a := Nat.mod_lt _ (by omega)
  have he : j+k*a=w := by rw [Nat.mul_comm k];exact Nat.mod_add_div ..
  have he' : j*(a-1)+j=j*a := by rw [←Nat.mul_succ,show (a-1).succ=a by omega]
  have hj' : j*(a-1)≤E a := by
    rw [E,sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hx : j+k≤b := by
    by_contra! h
    have hv := Nat.mul_le_mul_right a h
    rw [Nat.succ_mul,add_mul] at hv
    unfold w at he
    omega
  have hp : 0<j+k := by
    apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨hj0,hk0⟩ := Nat.add_eq_zero_iff.mp h
    rw [hj0,hk0,zero_mul] at he
    unfold w at he
    omega
  have hy : b-(j+k)<b := by omega
  have ht : (b-(j+k))*a+j*a+k*a=b*a := by
    rw [add_assoc,←add_mul,←add_mul,Nat.sub_add_cancel hx]
  have hv : j*(a-1)∈slant a := mem_image_of_mem _ (mem_range.mpr hj)
  exact ⟨_,exact_peg ha hy,_,hv,by unfold w at he;omega⟩

theorem mixed (ha : 3≤a) (b : ℕ) :
    Mixed (frame a b) (slant a) (lengthD a b) (E a) := by
  refine ⟨slant_bound a,?_⟩
  intro s hs
  have hd := (end_length ha b).2.2
  by_cases he : leftPos a b≤s
  · obtain ⟨i,hi,j,hj,he⟩ := slant_end (s:=s-leftPos a b) ha (by omega)
    exact ⟨leftPos a b+i,high_sub (mem_Ico.mpr (by omega)),j,hj,by omega⟩
  by_cases hl : s<E a+a
  · obtain ⟨i,hi,j,hj,he⟩ := slant_end ha hl
    exact ⟨i,low_sub (mem_range.mpr hi),j,hj,he⟩
  exact slant_mid ha (by omega) (by omega)

end Turn.Join

end Directions
