module

public import Lift30.Background.Groups.BeadPalindrome

/-!
# Folding a word at the center, including the possible central obstruction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
variable {b' : Bool} {K : Finset ℕ}

def front (r : ℕ) := Ico 1 (r/2+1)

def unfoldWord (r : ℕ) (b : Bool) (K : Finset ℕ) :=
  (Ico 1 r).filter fun i => if i≤r/2 then i∈K else (r-i∈K ↔ b=true)

theorem front_in (_hr : 0<r) : front r⊆Ico 1 r := by
  intro i hi
  rw [front,mem_Ico] at hi
  rw [mem_Ico]
  omega

theorem first_half (hr : 0<r) (hk : K⊆front r) (b : Bool) :
    unfoldWord r b K∩front r=K := by
  ext i
  rw [mem_inter,unfoldWord,mem_filter]
  by_cases hi : i∈front r
  · have h : i≤r/2 := by rw [front,mem_Ico] at hi;omega
    simp [hi,front_in hr hi,h]
  simp [hi,show i∉K from fun h => hi (hk h)]

theorem second_half (hs : b'=true ∨ Odd r) (K) :
    Symm r b' (unfoldWord r b' K) := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  have hj : r-i∈Ico 1 r := by rw [mem_Ico];omega
  simp only [unfoldWord,mem_filter,hi,hj,true_and,show r-(r-i)=i by omega]
  rcases lt_trichotomy i (r-i) with h|h|h
  · rw [ite_eq_left (by omega),ite_eq_right (by omega)]
    tauto
  · have hb : b'=true := hs.resolve_right (by rw [Nat.odd_iff];omega)
    rw [hb,←h]
    simp
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]

theorem recover_fold (hk : K⊆Ico 1 r) (hs : Symm r b' K) :
    unfoldWord r b' (K∩front r)=K := by
  ext i
  by_cases hi : i∈Ico 1 r
  · rw [unfoldWord,mem_filter,and_iff_right hi]
    split
    · rw [mem_inter,and_iff_left (by rw [front,mem_Ico];obtain ⟨_,_⟩ := mem_Ico.mp hi;omega)]
    have hj : r-i∈front r := by rw [front,mem_Ico];obtain ⟨_,_⟩ := mem_Ico.mp hi;omega
    rw [mem_inter,and_iff_left hj]
    exact (hs _ hi).symm
  exact iff_of_false (fun h => hi (mem_filter.mp h).1) (fun h => hi (hk h))

theorem fixed_center_word (hr : 0<r) (hs : Symm r b' K) : b'=true ∨ Odd r := by
  by_contra! h
  obtain ⟨hb,he⟩ := h
  rw [Nat.even_iff] at he
  have hh := hs (r/2) (by rw [mem_Ico];omega)
  rw [show r-r/2=r/2 by omega] at hh
  tauto

end Turn.Neck

end Directions
