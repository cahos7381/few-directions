module

public import Lift30.Background.Supports.StrideSums

/-!
# Choosing the initial run and the number of new isolated vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Run

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}

theorem loss (ha : 2≤a) : a.choose 2 = (a-2).choose 2+(2*a-3) := by
  have he : a=a-2+1+1 := by omega
  conv => lhs;rw [he,Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_succ_succ,
    Nat.choose_one_right]
  change a-2+1+(a-2+(a-2).choose 2)=_
  omega

/-- The first a consecutive terms and the term b achieve every possible deficit.
The remaining n-a-1 terms can be chosen to contribute no additional equalities. -/
theorem select_row (ht : 2≤t) (hn : t<n) (hl : 2*n≤m+3)
    (hu : m+(t-2).choose 2≤n.choose 2) :
    ∃ a b, t≤a ∧ a<n ∧ a≤b ∧ b≤2*a-2 ∧
      m+(a+1).choose 2=(b+a-1)+n.choose 2 := by
  induction n generalizing m with
  | zero => omega
  | succ a ih =>
    by_cases hh : m≤3*a-3
    · exact ⟨a,m+1-a,by omega,by omega,by omega,by omega,by omega⟩
    have he : (a+1).choose 2=a+a.choose 2 := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
    rw [he] at hu ⊢
    have ht' : t<a := by
      have := loss ht
      by_contra! h
      rw [show a=t by omega] at hu
      omega
    obtain ⟨c,b,hc,ha,hb,hbc,hm⟩ := ih (m:=m-a) ht' (by omega) (by omega)
    exact ⟨_,_,hc,by omega,hb,hbc,by omega⟩

theorem bridge (ht : 2≤t) (hn : t≤n) (hl : 2*n≤m+3)
    (hu : m+(t-2).choose 2≤n.choose 2) :
    m+3=2*n ∨ ∃ a b, t≤a ∧ a<n ∧ a≤b ∧ b≤2*a-2 ∧
      m+(a+1).choose 2=(b+a-1)+n.choose 2 := by
  rcases hn.eq_or_lt with rfl|hh
  · have := loss ht;left;omega
  exact .inr (select_row ht hh hl hu)

end Turn.Run

end Directions
