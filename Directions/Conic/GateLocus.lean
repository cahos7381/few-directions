module

public import Directions.Conic.GateMiddle

/-!
# Exact index tests for a prescribed loss
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def Loss (A : Finset ℂ) (e : ℕ) (s : ℂ) := s∈products A ∧ tally A s+e=A.card

theorem single_loss (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct g (2*n-2)) (he : e≤2) :
    Loss (arc g n) e s ↔ ∃ r, s=g^r ∧ teeth n r+e=n := by
  have hz := unit_ne hg
  unfold Loss
  rw [single_labels hg hd (by omega),hd.card hz (by omega)]
  constructor
  · rintro ⟨h,ht⟩
    obtain ⟨r,hr,hl,rfl⟩ := mem_first.mp h
    rw [tally_single hn hd hz (by omega)] at ht
    exact ⟨_,rfl,ht⟩
  rintro ⟨r,rfl,h⟩
  have hh : 1≤r ∧ r≤2*n-3 := by
    unfold teeth width at h
    split at h <;> omega
  exact ⟨mem_first.mpr ⟨_,hh.1,hh.2,rfl⟩,by rw [tally_single hn hd hz (by omega),h]⟩

theorem paired_list (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1)) :
    s∈products (doubleArc g n) ↔
      (∃ r, 1≤r ∧ r≤2*((n+1)/2)-3 ∧ s=g^r) ∨ (∃ r<n-1,s=-g^r) := by
  have he : (n+1)/2+n/2=n := by omega
  have hd' : Distinct (g^2) ((n+1)/2+n/2-1) := by rwa [he]
  rw [doubleArc,paired_labels hg hd' (by omega) (by omega),he,mem_union,mem_first,mem_tile]
  simp only [neg_one_mul,eq_comm]

theorem paired_loss (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1)) (he : e≤2) :
    Loss (doubleArc g n) e s ↔
      (∃ r, s=g^r ∧ twins n r+e=n) ∨ (∃ r,s=-g^r ∧ across n r+e=n) := by
  have hz := unit_ne hg
  unfold Loss
  rw [paired_list hn hg hd,double_size hn hg hd]
  constructor
  · rintro ⟨h,ht⟩
    rcases h with ⟨r,hr,hl,rfl⟩|⟨r,hr,rfl⟩
    · rw [tally_inside hn hd hz (by omega)] at ht
      exact .inl ⟨_,rfl,ht⟩
    rw [tally_between hn hd hz hr] at ht
    exact .inr ⟨_,rfl,ht⟩
  rintro (⟨r,rfl,h⟩|⟨r,rfl,h⟩)
  · have hh : 1≤r ∧ r≤2*((n+1)/2)-3 := by
      obtain ⟨h₀,h₁,h₂⟩ := peak_twins (r:=r) hn
      omega
    exact ⟨.inl ⟨_,hh.1,hh.2,rfl⟩,by rw [tally_inside hn hd hz (by omega)];exact h⟩
  have hh : r<n-1 := by unfold across width at h;omega
  exact ⟨.inr ⟨_,hh,rfl⟩,by rw [tally_between hn hd hz hh];exact h⟩

end Turn.Shapes

end Directions
