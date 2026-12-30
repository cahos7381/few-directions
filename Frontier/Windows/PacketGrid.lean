/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketTarget

/-!
# Partitioning the target into finitely many principal classes
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open LineBound

/-- Different classes may share directions or even points. No bound is
needed for the lines not contained in a single class. -/
theorem packet_partition (q K D : ℕ) (A : Finset ℝ) :
    ∃ k : ℕ, ∀ {R : ℝ → Finset ℂ} {X Y Z : Finset ℂ} {B T : ℕ}
      {G : ℕ → Finset ℂ} {s : ℂ → ℂ} {I : Finset (ℤ × ℤ)} {p : ℤ × ℤ → ℂ × ℂ},
      X.card ≤ D*T → (∀ a ∈ A, (R a).card ≤ D*T ∧ LineBound (R a) B) →
      2*q*D*Z.card < T → (B+1)^k < T → (∀ i < T, (G i).card ≤ K) →
      Set.InjOn p ↑I → (∀ a ∈ I, (p a).1 ∈ X ∧
        ((p a).2 ∈ Z ∨ ∃ i ∈ A, (p a).2 ∈ R i) ∧
        ∃ j < T, GoodColumn Y s (G j) (p a).1 (p a).2) → q*I.card < T^2 := by
  obtain ⟨k,h⟩ := packet_grid (2*q*(A.card+1)) K D
  refine ⟨k,?_⟩
  intro R X Y Z B T G s I p hx hr hz ht hg hi he
  let J (i : ℝ) := I.filter fun w => (p w).2 ∈ R i
  let U := I.filter fun w => (p w).2 ∈ Z
  have hh (i) (h' : i ∈ A) : 2*q*(A.card+1)*(J i).card < T^2 := by
    have hJ : J i ⊆ I := filter_subset ..
    refine h (Y:=Y) (s:=s) hx (hr i h').1 hg
      (hi.mono (coe_subset.mpr hJ)) ?_ (hr i h').2 ht
    intro a hw
    exact ⟨(he a (hJ hw)).1,(mem_filter.mp hw).2,(he a (hJ hw)).2.2⟩
  have hU : 2*q*U.card < T^2 := by
    have hu : U.card ≤ X.card*Z.card := by
      rw [←card_product]
      apply card_le_card_of_injOn p _ (hi.mono (coe_subset.mpr (filter_subset ..)))
      intro a hw
      exact mem_product.mpr ⟨(he _ (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩
    calc
      _ ≤ 2*q*(D*T*Z.card) := Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_right _ hx))
      _ = 2*q*D*Z.card*T := by ring
      _ < T*T := Nat.mul_lt_mul_of_pos_right hz ((Nat.zero_le _).trans_lt ht)
      _ = _ := (sq _).symm
  have hJ : 2*q*(A.biUnion J).card ≤ T^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos A.card)
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)).trans
    rw [mul_left_comm,←mul_assoc,mul_sum]
    apply (sum_le_sum fun i h => (hh i h).le).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hs : I ⊆ U ∪ A.biUnion J := by
    intro w hw
    rcases (he w hw).2.1 with h|⟨i,h₁,h₂⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,h⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,h₁,mem_filter.mpr ⟨hw,h₂⟩⟩)
  have hc := Nat.mul_le_mul_left (2*q) ((card_le_card hs).trans (card_union_le ..))
  rw [mul_add] at hc
  rw [mul_assoc,mul_assoc,mul_assoc] at hc
  rw [mul_assoc] at hJ hU
  omega

end Directions.BandGap.Lift.Rich
