/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedStep

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Extending the shape of a retained initial window by one point. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

variable {r : List ℕ} {fresh : Bool}

def grow (m : List ℕ) : Bool → List ℕ
  | true => m++[1]
  | false => m.dropLast++[n m (m.length-1)+1]

theorem grow_length (m : List ℕ) (fresh : Bool) :
    (grow m fresh).length = (if fresh=true then m.length else m.length-1)+1 := by
  cases fresh <;> simp [grow]

theorem grow_early (hi : i < (grow m fresh).length-1) :
    i < m.length ∧ n (grow m fresh) i = n m i := by
  cases fresh with
  | true =>
    simp only [grow,List.length_append,List.length_cons,List.length_nil] at hi
    have h : i < m.length := by omega
    exact ⟨h,by rw [n,n,grow,List.getElem?_append_left h]⟩
  | false =>
    have h : i < m.dropLast.length := by
      rw [grow_length] at hi
      simp only [Bool.false_eq_true,ite_false] at hi
      rw [List.length_dropLast];omega
    rw [List.length_dropLast] at h
    refine ⟨by omega,?_⟩
    rw [n,n,grow,List.getElem?_append_left (by rw [List.length_dropLast];exact h),
      List.getElem?_dropLast]
    simp only [h,ite_true]

theorem grow_last (m : List ℕ) (fresh : Bool) :
    n (grow m fresh) ((grow m fresh).length-1) =
      if fresh=true then 1 else n m (m.length-1)+1 := by
  have h (l : List ℕ) (a : ℕ) : n (l++[a]) ((l++[a]).length-1) = a := by
    rw [n,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,
      List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  cases fresh <;> simp only [grow,h] <;> rfl

theorem grow_fit (F : Fits m w f) (fresh : Bool) : lastFit (grow m fresh) w f := by
  intro i a hi ha he
  rcases lt_or_eq_of_le (show i ≤ (grow m fresh).length-1 by omega) with ht|rfl
  · obtain ⟨h,h'⟩ := grow_early ht
    exact F _ _ h (by rwa [←h'])
  rw [grow_last] at ha he
  specialize he rfl
  cases fresh with
  | true =>
    simp only [ite_true] at ha he
    omega
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ha he
    rw [grow_length]
    simp only [Bool.false_eq_true,ite_false,Nat.add_sub_cancel]
    have hm : m ≠ [] := by intro h;subst m;simp [n] at ha he;omega
    have := List.length_pos_iff.mpr hm
    exact F _ _ (by omega) (by omega)

theorem list_strict (hm : ∀ i, i < m.length → 0 < n m i)
    (hl : r.length ≤ m.length) (hle : ∀ i, i < r.length → n r i ≤ n m i) :
    r=m ∨ r.sum < m.sum := by
  induction m generalizing r with
  | nil =>
    left
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
  | cons a m ih =>
    have h₀ : 0 < a := hm 0 (by simp)
    cases r with
    | nil =>
      right
      rw [List.sum_nil,List.sum_cons]
      omega
    | cons b r =>
      have h₁ : b ≤ a := hle 0 (by simp)
      have ht := ih (r:=r) (fun i hi => hm (i+1) (by simpa)) (by simpa using hl)
        (fun i hi => hle (i+1) (by simpa))
      rw [List.sum_cons,List.sum_cons]
      rcases ht with rfl|ht
      · rcases h₁.eq_or_lt with rfl|h
        · exact Or.inl rfl
        exact Or.inr (by omega)
      exact Or.inr (by omega)

end MixCert

end Directions.Critical
