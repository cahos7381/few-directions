/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.RealTower.TowerDigits
public import Odd31.RealTower.TowerAngles

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Planar witnesses obtained from a finite real digit set. -/

namespace Boundary

namespace Tower

open Words

def tower (q : ℝ) (n : ℕ) := layers q (digits (n^2) q n) n

theorem tower_range (q : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (range (n^2)).image Nat.cast ⊆ tower q n := by
  have hm : 2 ≤ n^2 := by nlinarith
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  apply seed_subset q _ (by omega)
  cases n with
  | zero => omega
  | succ n =>
    exact digit_mem.mpr ⟨i,mem_range.mp hi,0,digit_zero hm q n,by simp⟩

theorem tower_facts {q : ℝ} {n : ℕ} (hq : 1 < q) (hn : 2 ≤ n) :
    let A := tower q n
    (0:ℝ) ∈ A ∧ (1:ℝ) ∈ A ∧ n^2 ≤ A.card ∧ A.card ≤ n*(digits (n^2) q n).card ∧
    (A.image (· + 1) \ A).card ≤ A.card/n ∧
    (A.image (q * ·) \ A).card ≤ A.card/n := by
  have hp : 0 < n := by omega
  have hm : 2 ≤ n^2 := by nlinarith
  have hq' : q ≠ 0 := by linarith
  have h := tower_range q hn
  refine ⟨?_,?_,?_,layers_card q _ n,?_,?_⟩
  · exact h (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)
  · exact h (mem_image.mpr ⟨1,mem_range.mpr (by omega),by simp⟩)
  · have ht := card_le_card h
    rwa [card_image_of_injective _ Nat.cast_injective,card_range] at ht
  · rw [Nat.le_div_iff_mul_le hp,Nat.mul_comm]
    exact translate_card hq' hp
  rw [Nat.le_div_iff_mul_le hp,Nat.mul_comm]
  exact dilate_card hq' _ n

theorem witness_sharp {q : ℝ} {n : ℕ} (hq : 1 < q) (hn : 2 ≤ n) :
    ∃ (P : Finset ℂ) (k : ℕ), ¬Collinear ℝ (P : Set ℂ) ∧ (0:ℂ)∈P ∧ (1:ℂ)∈P ∧
      ¬Pattern P 0 1 ∧ (sectionLine P 0 1).card = k ∧ P.card = k+3 ∧
      n^2 ≤ k ∧ k ≤ n*(Words.digits (n^2) q n).card ∧
      (lines P).card ≤ k+2+2*(k/n) := by
  obtain ⟨h₀,h₁,hl,hu,ha,hb⟩ := tower_facts hq hn
  refine ⟨plane q (tower q n),(tower q n).card,noncollinear q h₀ h₁,?_,?_,
    no_pattern hq _,section_card hq _,plane_card hq _,hl,hu,direction_bound h₀ h₁ ha hb⟩
  · simpa using horizontal q h₀
  simpa using horizontal q h₁

theorem witness {q : ℝ} {n : ℕ} (hq : 1 < q) (hn : 2 ≤ n) :
    ∃ (P : Finset ℂ) (k : ℕ), ¬Collinear ℝ (P : Set ℂ) ∧ (0:ℂ)∈P ∧ (1:ℂ)∈P ∧
      ¬Pattern P 0 1 ∧ (sectionLine P 0 1).card = k ∧ P.card = k+3 ∧
      n^2 ≤ k ∧ k ≤ n*(Words.digits (n^2) q n).card ∧
      (lines P).card ≤ k+4+2*(k/n) := by
  obtain ⟨P,k,hp,h₀,h₁,hn',hs,hc,hl,hu,hd⟩ := witness_sharp hq hn
  exact ⟨P,k,hp,h₀,h₁,hn',hs,hc,hl,hu,by omega⟩

theorem witness_mul {q : ℝ} {n : ℕ} (hq : 1 < q) (hn : 2 ≤ n) :
    ∃ (P : Finset ℂ) (k : ℕ), ¬Collinear ℝ (P : Set ℂ) ∧ (0:ℂ)∈P ∧ (1:ℂ)∈P ∧
      ¬Pattern P 0 1 ∧ (sectionLine P 0 1).card = k ∧ P.card = k+3 ∧
      n^2 ≤ k ∧ k ≤ n*(Words.digits (n^2) q n).card ∧
      n*(lines P).card ≤ n*(k+2)+2*k := by
  obtain ⟨P,k,hp,h₀,h₁,hn',hs,hc,hl,hu,hd⟩ := witness_sharp hq hn
  refine ⟨P,k,hp,h₀,h₁,hn',hs,hc,hl,hu,?_⟩
  calc
    _ ≤ n * (k+2+2*(k/n)) := Nat.mul_le_mul_left _ hd
    _ = n*(k+2)+2*(n*(k/n)) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_div_le k n)) _

end Tower

end Boundary

end Directions.Critical
