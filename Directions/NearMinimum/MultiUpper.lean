module

public import Directions.NearMinimum.PoleDelete

/-!
# Three small direction counts at prescribed interior size

The constructions use one or two intersections of tangents to a regular
polygon, sometimes followed by the removal of one hidden vertex.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Twin

variable {h k n m r : ℕ}

def Attains (n k m : ℕ) : Prop :=
  ∃ P : Finset ℂ, P.card = n ∧ General P ∧ (innerPoints P).card = k ∧ (lines P).card = m

theorem solo_four (hn : 2*k+3 < n) (he : Even n ∨ Even k)
    (hnr : n ≠ 4*k+5) : Attains n k (2*n-4) := by
  have a : Short (n-1) (k+1) := ⟨by omega,by omega⟩
  have h : Odd (n-1) ∨ Odd (k+1) := by
    simp only [Nat.even_iff] at he
    simp only [Nat.odd_iff]
    omega
  have v := Solo.exists_pole a h (by omega)
  refine ⟨_,by rw [v.card];omega,v.general,by rw [v.inner_eq,a.pieces];omega,?_⟩
  have hc := v.direction_count
  rw [v.card] at hc
  omega

theorem solo_three (hn : 2*k+4 < n) (ho : Odd n) : Attains n k (2*n-3) := by
  have a : Short n (k+2) := ⟨by omega,by omega⟩
  have v := Solo.exists_pole a (Or.inl ho) (by rw [Nat.odd_iff] at ho;omega)
  have hc : (innerPoints (Solo.config n (pole n (k+2)))).card = k+1 := by
    rw [v.inner_eq,a.pieces];omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (innerPoints (Solo.config n (pole n (k+2)))).card by omega)
  have hsize := v.card
  refine ⟨_,?_,v.general.mono (erase_subset x _),?_,?_⟩
  · rw [card_erase_of_mem (mem_inner.mp hx).1];omega
  · rw [erase_inside v.general (by omega) hx,card_erase_of_mem hx];omega
  have := v.after_delete (by omega) hx
  omega

theorem twin_four (hn : k+4 < n) (ho : Odd n) (hk : k%4 = 3)
    (hnr : n ≠ 2*k+7) : Attains n k (2*n-4) := by
  let r := (k+1)/2+1
  have a : Admissible (n-1) r := by
    rw [Nat.odd_iff] at ho
    unfold r
    exact ⟨⟨by omega,by omega⟩,Nat.even_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
      fun h => (hnr (by omega)).elim⟩
  have v := a.valid
  have hc : (innerPoints (config (n-1) (pole (n-1) r))).card = k+1 := by
    rw [a.inner v];unfold r;omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (innerPoints (config (n-1) (pole (n-1) r))).card by omega)
  have hx' : x ∈ roots (n-1) := by
    have hh := hx
    rw [v.inner_eq] at hh
    exact (mem_union.mp hh).elim (fun h => (mem_arc.mp h).1) (fun h => (mem_arc.mp h).1)
  have hsize := v.card
  have hsize' := card_erase_of_mem (mem_inner.mp hx).1
  refine ⟨_,by omega,v.general.mono (erase_subset x _),?_,?_⟩
  · rw [v.erase_eq hx',card_erase_of_mem hx];omega
  have := v.after_delete (by omega) hx'
  omega

theorem multi_four (hn : 4*k+7 < n) (he : Even n ∨ k%4 ≠ 1) :
    Attains n k (2*n-4) := by
  by_cases h : Even n ∨ Even k
  · exact solo_four (by omega) h (by omega)
  simp only [Nat.even_iff] at h he
  exact twin_four (by omega) (Nat.odd_iff.mpr (by omega)) (by omega) (by omega)

def multiMin (n k : ℕ) : ℕ :=
  if Even n ∧ 4 ∣ k then 2*n-6
  else if Odd n ∧ k%4 = 1 then 2*n-3
  else 2*n-4

theorem multi_upper (hn : 4*k+7 < n) : Attains n k (multiMin n k) := by
  unfold multiMin
  split
  next he =>
    have ha : Allowed n k := ⟨he.1,he.2,by omega,fun e => by omega⟩
    obtain ⟨hg,hc,hi,hm⟩ := ha.realize
    exact ⟨_,hc,hg,hi,by omega⟩
  split
  next he => exact solo_three (by omega) he.1
  next he =>
    apply multi_four hn
    rw [Nat.odd_iff] at he
    rw [Nat.even_iff]
    omega

end Directions
