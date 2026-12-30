module

public import Lift30.Background.Structure.StableCount

/-!
# Attainability with quadratically many holes and linearly many unpaired vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

variable {D m l b : ℕ}

theorem cut_family (hd : 2 ≤ D) (hm : l+b+D+2 ≤ m) :
    ∃ A P M, OneLayer A (4*m) ∧ (roots (4*m) \ A).card = 2*l+b ∧ imbalance A = b ∧
      Exact P A (A.card+2*(D-1)) (2*(D-1)) M ∧
      Marked (insert 0 P) A (A.card+2*(D-1)+1) (2*(D-1)+1) M ∧
      M+D^2 = D*P.card+1+2*l+D*b ∧
      M+D^2+D = D*(insert 0 P).card+1+2*l+D*b := by
  obtain ⟨A,P,ha,hc,hb,g,g'⟩ := paired_cut (m := m) (k := D-1) (l := l) (b := b) (by omega)
  have hh : 0 < 4*m := by omega
  refine ⟨A,P,_,ha,?_,hb,g,g',?_,?_⟩
  · rw [card_sdiff_of_subset ha.sub,card_roots hh];omega
  · rw [g.size]
    generalize ht : D-1 = k at *
    rw [show D = k+1 by omega]
    linear_combination -hc
  rw [g'.size]
  generalize ht : D-1 = k at *
  rw [show D = k+1 by omega]
  linear_combination -hc

theorem order_family (hd : 2 ≤ D) (hm : D^2+D+2 ≤ m) {r : ℕ}
    (ht : (r = D*(D-1) ∧ b = 0) ∨ (r = D-1 ∧ b = D-1)) :
    ∃ A P M, OneLayer A (4*m) ∧ (roots (4*m) \ A).card = r ∧ imbalance A = b ∧
      Exact P A (A.card+2*(D-1)) (2*(D-1)) M ∧
      Marked (insert 0 P) A (A.card+2*(D-1)+1) (2*(D-1)+1) M ∧
      M+(D-1) = D*P.card ∧ M+(2*D-1) = D*(insert 0 P).card := by
  have h₁ : D*(D-1)+D = D^2 := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,show D-1+1 = D by omega,pow_two]
  obtain ⟨l,h₂,h₃,h₄⟩ : ∃ l : ℕ, 2*l+b = r ∧ 2*l+D*b = D*(D-1) ∧ l+b+D+2 ≤ m := by
    rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have he := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self D)
      exact ⟨D*(D-1)/2,by omega,by rw [mul_zero];omega,by omega⟩
    exact ⟨0,by omega,by omega,by omega⟩
  obtain ⟨A,P,M,ha,hr,hb,g,g',h₅,h₆⟩ := cut_family hd h₄
  exact ⟨A,P,M,ha,hr.trans h₂,hb,g,g',by omega,by omega⟩

end LinearBound

end Directions
