module

public import Directions.NearMinimum.TwinList
public import Directions.NearMinimum.EvenOddClasses

/-!
# Odd total size with at least two interior points at 2n−4 directions

The finite list consists of the full single-pole configuration when
k is even and the separate two-pole deletion classes for residues
0 and 3 modulo 4.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {n k : ℕ}

open Twin

open scoped Classical in
def oddMultiList (n k : ℕ) :=
  if Even k then insert (affineClass (Solo.plain n k)) (punctured n k) else punctured n k

theorem in_oddMultiList {A : Set (Finset ℂ)} :
    A ∈ oddMultiList n k ↔
      (Even k ∧ A = affineClass (Solo.plain n k)) ∨ A ∈ punctured n k := by
  classical
  by_cases h : Even k <;> simp [oddMultiList,h]

theorem odd_multi_classes (hn : 10^15 ≤ n) (ho : Odd n) (hi : 2 ≤ k) (hk : 4*k+37 < n) :
    multiClasses n k (2*n-4) = ↑(oddMultiList n k) := by
  ext A
  rw [mem_coe,in_oddMultiList]
  constructor
  · rintro ⟨P,hg,hc,hk',hm,rfl⟩
    obtain ⟨F,h,p,he,v,e⟩ := odd_multiple_models (by omega) hg (by rwa [hc])
      (by omega) (by omega) (by omega)
    have h₁ := (card_image_of_injective P F.injective).trans hc
    have h₂ := (card_inner_image F P).trans hk'
    rw [←affineClass_image F]
    rcases e with e|⟨x,hx,e⟩
    · rw [e] at h₁ h₂ ⊢
      exact Or.inl ⟨h₂ ▸ v.even_inner he,v.canonical h₁ h₂⟩
    rw [e] at h₁ h₂ ⊢
    exact Or.inr ((v.both he).in_punctured (by omega) hx h₁ h₂)
  rintro (⟨he,rfl⟩|hA)
  · exact Solo.plain_class (by omega) (Or.inr he)
  exact punctured_sub (by omega) ho hA

def oddMultiCount (n k : ℕ) : ℕ :=
  if k%4 = 0 then 1 + (n-1-k + (if n%4 = 3 then 2 else 0))/4
  else if k%4 = 1 then 0 else if k%4 = 2 then 1 else (k+1)/4

theorem oddMultiList_card (ha : 4*k+37 < n) (ho : Odd n) :
    (oddMultiList n k).card = oddMultiCount n k := by
  classical
  unfold oddMultiList oddMultiCount
  have he : (n-1)%4 = 2 ↔ n%4 = 3 := by omega
  split
  next h =>
    rw [card_insert_of_notMem (plain_not_mem ha ho),punctured_card ha ho,puncturedCount]
    simp only [he]
    rw [Nat.even_iff] at h
    split_ifs <;> omega
  next h =>
    rw [punctured_card ha ho,puncturedCount]
    simp only [he]
    rw [Nat.even_iff] at h
    split_ifs <;> omega

theorem odd_multi_count (hn : 10^15 ≤ n) (ho : Odd n) (hi : 2 ≤ k) (hk : 4*k+37 < n) :
    (multiClasses n k (2*n-4)).Finite ∧
      (multiClasses n k (2*n-4)).ncard = oddMultiCount n k := by
  rw [odd_multi_classes hn ho hi hk,Set.ncard_coe_finset,oddMultiList_card hk ho]
  exact ⟨finite_toSet _,rfl⟩

end Directions
