module

public import Lift30.Background.Orders.RayBounds

/-!
# Reduction to finding a square root number of vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ray

open scoped Classical
open Wiring Corners Jet
variable {P A B U O : Finset ℂ} {a b c d p q x y : ℂ} {F : PlaneMap}
  {h m n v o r s k j L M W : ℕ}

def threshold (v m h : ℕ) : Prop :=
  54*m ≤ v^2 ∨ (¬4 ∣ h ∧ 48*m ≤ v^2) ∨ (Odd h ∧ 12*m ≤ (v-2)^2)

theorem rules_out (hm : 1 ≤ m) (hl : Limits v m h) (ht : threshold v m h) : False := by
  rcases ht with ht|⟨he,ht⟩|⟨ho,ht⟩
  · have := hl.1
    omega
  · have := hl.2.1 he
    omega
  have hv : 2 ≤ v := by
    by_contra! hc
    rw [Nat.sub_eq_zero_of_le hc.le] at ht
    omega
  have hx := hl.2.2 ho
  have := drop_sq hv
  omega

theorem force (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hs : A ⊆ P) (hh : 0 < h) (ha : A.image F ⊆ roots h)
    (ht : threshold A.card (lines P).card h) : fits P := by
  by_contra hf
  exact rules_out (enough_directions (by omega))
    (affine_bounds hg hn hm hf hs hh ha) ht

def witness (P : Finset ℂ) := ∃ (A : Finset ℂ) (F : PlaneMap) (h : ℕ),
  A ⊆ P ∧ 0 < h ∧ A.image F ⊆ roots h ∧ 54*(lines P).card ≤ A.card^2

theorem iff_witness (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) : fits P ↔ witness P := by
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨P,F,(lines P).card,Subset.refl _,enough_directions (by omega),hF,?_⟩
    nlinarith [Nat.mul_le_mul_right P.card hn]
  rintro ⟨A,F,h,hs,hh,ha,ht⟩
  exact force hg hn hm hs hh ha (Or.inl ht)

theorem size_witness (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) :
    fits P ↔ ∃ (A : Finset ℂ) (F : PlaneMap) (h : ℕ),
      A ⊆ P ∧ 0 < h ∧ A.image F ⊆ roots h ∧ 9*Nat.sqrt P.card+9 ≤ A.card := by
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨P,F,(lines P).card,Subset.refl _,enough_directions (by omega),hF,?_⟩
    have hx := Nat.sqrt_le' P.card
    by_cases ht : Nat.sqrt P.card ≤ 18
    · omega
    nlinarith [Nat.mul_le_mul_right (Nat.sqrt P.card) (not_le.mp ht).le]
  rintro ⟨A,F,h,hs,hh,ha,ht⟩
  have hu := Nat.lt_succ_sqrt' P.card
  exact force hg hn hm hs hh ha (Or.inl (by nlinarith [Nat.pow_le_pow_left ht 2]))

end Ray

end Directions
