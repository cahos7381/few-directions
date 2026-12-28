module

public import Directions.NearMinimum.BoundaryFormula

/-!
# Closed class counts for every parity

A right-angle defect can remove the ordinary contribution, add one
or two exceptional classes, or prevent the restoration of a second pole.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Twin Cardinal

variable {n k : ℕ}

namespace Solo

def oddCount (n k : ℕ) : ℕ :=
  (if firstCase n k then 1 else 0) + (if secondCase n k then 1 else 0)

def evenCount (n k : ℕ) : ℕ :=
  1 + (if ¬(n = 4*k+4 ∧ 3 ∣ n) then 1 else 0) +
    (if n = 4*k+2 ∧ 3 ∣ n+2 then 1 else 0) +
    (if n = 4*k+10 ∧ 3 ∣ n+2 then 2 else 0)

def includeIf (s : Finset Index) (p : Prop) [Decidable p] : Finset Index := if p then s else ∅

theorem mem_incl {s : Finset Index} {p : Prop} [Decidable p] {x : Index} :
    x ∈ includeIf s p ↔ x ∈ s ∧ p := by
  by_cases hp : p <;> simp [includeIf,hp]

theorem odd_card (hn : 42 ≤ n) (ha : 2*k+4 ≤ n) (ho : Odd n) :
    (indices n k).card = oddCount n k := by
  have he : indices n k = includeIf {(0,0,0)} (firstCase n k) ∪
      includeIf {(2,0,(n+1)/4-(k+1))} (secondCase n k) := by
    ext ⟨d,i,j⟩
    rw [odd_indices hn ha ho,mem_union,mem_incl,mem_incl]
    simp only [mem_singleton,Prod.mk.injEq,and_assoc]
  rw [he]
  by_cases hx : firstCase n k <;> by_cases hy : secondCase n k <;>
    simp [includeIf,hx,hy,oddCount]

theorem even_card (hn : 42 ≤ n) (ha : 2*k+4 ≤ n) (he : Even n) (ho : Odd k) :
    (indices n k).card = evenCount n k := by
  have ht : indices n k = {(0,0,0)} ∪
      (includeIf {(1,0,0)} (¬(n = 4*k+4 ∧ 3 ∣ n)) ∪
      (includeIf {(3,0,0)} (n = 4*k+2 ∧ 3 ∣ n+2) ∪
      includeIf {(3,0,2),(3,1,1)} (n = 4*k+10 ∧ 3 ∣ n+2))) := by
    ext ⟨d,i,j⟩
    rw [even_indices hn ha he ho,mem_union,mem_union,mem_union,mem_incl,mem_incl,mem_incl]
    simp only [mem_insert,mem_singleton,Prod.mk.injEq,←and_or_left,and_assoc]
  rw [ht]
  by_cases hx : n = 4*k+4 ∧ 3 ∣ n <;>
    by_cases hy : n = 4*k+2 ∧ 3 ∣ n+2 <;>
    by_cases hz : n = 4*k+10 ∧ 3 ∣ n+2 <;>
    simp [includeIf,hx,hy,hz,evenCount] <;> split <;> decide

end Solo

namespace Twin

def revisedCount (n k : ℕ) : ℕ :=
  if k%4 = 0 ∧ ¬(n = 2*k+5 ∧ 3 ∣ n-1) then (n+1-k)/4
  else if k%4 = 3 ∧ ¬(n = 2*k+7 ∧ 3 ∣ n-1) then (k+1)/4 else 0

theorem revised (ha : 2*k+4 ≤ n) (ho : Odd n) :
    twinCount n k = revisedCount n k := by
  have he : Can n k ↔
      (k%4 = 0 ∧ ¬(n = 2*k+5 ∧ 3 ∣ n-1)) ∨
      (k%4 = 3 ∧ ¬(n = 2*k+7 ∧ 3 ∣ n-1)) := by
    simp only [Can,step,Nat.even_iff,Nat.odd_iff]
    rw [Nat.odd_iff] at ho;omega
  have hl : n%4 = 1 ∨ n%4 = 3 := by rw [Nat.odd_iff] at ho;omega
  unfold twinCount puncturedCount revisedCount
  split
  next h =>
    rcases he.mp h with h₁|h₂
    · rw [ite_eq_left h₁.1,ite_eq_left h₁];split <;> omega
    rw [ite_eq_right (by omega : k%4 ≠ 0),ite_eq_left h₂.1,ite_eq_right (fun h' => by omega),
      ite_eq_left h₂]
  next h =>
    have hh := mt he.mpr h
    rw [ite_eq_right (fun e => hh (Or.inl e)),ite_eq_right (fun e => hh (Or.inr e))]

theorem zero_even (hn : 42 ≤ n) (he : Even n) : twinCount n k = 0 := by
  have hh : ¬Can n k := by
    intro h;have := Nat.even_iff.mp h.2.1;rw [Nat.even_iff] at he;omega
  rw [twinCount,ite_eq_right hh]

end Twin

def closedCard (n k : ℕ) : Cardinal :=
  if Even n then if Even k then 𝔠 else (Solo.evenCount n k : Cardinal)
  else ((Solo.oddCount n k + Twin.revisedCount n k : ℕ) : Cardinal)

theorem closed_boundary (hn : 42 ≤ n) (ha : 2*k+4 ≤ n) :
    boundaryCard n k = closedCard n k := by
  by_cases he : Even n
  · by_cases hk : Even k
    · simp [boundaryCard,closedCard,he,hk]
    simp [boundaryCard,closedCard,he,hk,boundaryCount,
      Solo.even_card hn ha he (Nat.not_even_iff_odd.mp hk),Twin.zero_even hn he]
  have ho := Nat.not_even_iff_odd.mp he
  simp [boundaryCard,closedCard,he,boundaryCount,Solo.odd_card hn ha ho,Twin.revised ha ho]

theorem half_boundary_card (hn : 10^15 ≤ n) (hi : 2 ≤ k) (ha : 2*k+4 ≤ n) :
    Cardinal.mk (multiClasses n k (2*n-4)) = closedCard n k := by
  rw [dense_boundary_card (by decide : 0 < 2) (seven_two.trans hn) hi (by omega),
    closed_boundary (by omega) ha]

end Directions
