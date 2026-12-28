module

public import Directions.Reduction.MiddleCount

/-!
# A unit bound on the change of a middle radius
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

def shared (A B : Finset ℂ) (a b p : ℂ) :=
  (promote A a p ∩ promote B b p).card

theorem narrow (ha : a∉A) (hb : b∉B) (p q : ℂ) :
    shared A B a b p ≤ shared A B a b q + 1 := by
  have aux (x : ℂ) := promote_inter_both ha hb x
  by_cases he : a=b
  · subst b
    unfold shared
    have h₁ := aux p
    have h₂ := aux q
    simp only [ha,hb,and_false,and_true,show ind False = 0 by simp [ind]] at h₁ h₂
    omega
  by_cases h : a∈B ∨ b∈A
  · have hpr (x : ℂ) : (A∩B).card ≤ shared A B a b x ∧
        shared A B a b x ≤ (A∩B).card+1 := by
      have hu := aux x
      unfold shared
      simp only [ind,he,and_false,ite_false] at hu
      by_cases h₁ : x∈A <;> by_cases h₂ : x∈B <;>
        simp only [h₁,h₂,and_false,false_and,true_and,ite_true,ite_false] at hu <;>
        (try split_ifs at hu) <;> first | omega | tauto
    exact (hpr p).2.trans (Nat.add_le_add_right (hpr q).1 _)
  push Not at h
  have hu (x : ℂ) : shared A B a b x ≤ (A∩B).card ∧
      (A∩B).card ≤ shared A B a b x+1 := by
    have hc := aux x
    unfold shared
    simp only [ind,h.1,h.2,he,and_false,ite_false] at hc
    split at hc <;> omega
  exact (hu p).1.trans (hu q).2

theorem Sharp.complement (H : Sharp P h) (hp : p∈P) (ha : a∈P) (hb : b∈P)
    (he : slot P i a = h) (he' : slot P (i+1) b = h) :
    amount (P.erase p) h i +
      shared (bottom P h (slot P i)) (bottom P h (slot P (i+1))) a b p = h := by
  have hc := H.remaining hp
  unfold amount up shared
  rw [←H.bottom_del hp ha he,←H.bottom_del hp hb he',card_sdiff_add_card_inter,
    ((H.sep_del p).board i).bottom (by omega)]

theorem Sharp.tight (H : Sharp P h) (hp : p∈P) (hq : q∈P) (i : ℕ) :
    amount (P.erase p) h i ≤ amount (P.erase q) h i + 1 := by
  obtain ⟨a,ha,he⟩ := (H.proj.board i).get (show h<P.card by rw [H.size]; omega)
  obtain ⟨b,hb,he'⟩ := (H.proj.board (i+1)).get (show h<P.card by rw [H.size]; omega)
  have h₁ := H.complement hp ha hb he he'
  have h₂ := H.complement hq ha hb he he'
  have h₃ := narrow (show a∉bottom P h (slot P i) by simp [bottom,he])
    (show b∉bottom P h (slot P (i+1)) by simp [bottom,he']) q p
  omega

end Median

end Directions
