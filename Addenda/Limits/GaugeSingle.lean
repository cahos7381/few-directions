module

public import Addenda.Limits.GaugeFan

/-!
# Noncollision from disjoint direction budgets at the sharp scale
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Gauge

open scoped Classical
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

variable {M : ℂ → ℕ} {F : ℂ → Finset ℂ}

theorem Chart.obstruction (hc : Chart S x y) (hm : capacity S x y M)
    (hb : (∑ d∈dirs S x y, M d) ≤ m+(dirs S x y).card)
    (hi : i∈S) (hj : j∈S) (hn : i ≠ j) (hx : x i=x j) :
    3*S.card ≤ 2*m+2 := by
  have := weighted hc hm
  have := hc.double hm hi hj hn hx
  omega

theorem Chart.single (hc : Chart S x y) (hm : capacity S x y M)
    (hb : (∑ d∈dirs S x y, M d) ≤ m+(dirs S x y).card)
    (hs : 2*m+2 < 3*S.card) : Set.InjOn x ↑S := by
  intro i hi j hj he
  exact by_contra fun h => hs.not_ge (hc.obstruction hm hb hi hj h he)

theorem Chart.grouped (hc : Chart S x y)
    (hr : capacity S x y (fun d => (F d).card + 1))
    (hd : (↑(dirs S x y) : Set ℂ).PairwiseDisjoint F)
    (hf : ∀ d∈dirs S x y, F d ⊆ D)
    (hs : 2*D.card+2 < 3*S.card) : Set.InjOn x ↑S := by
  refine hc.single hr ?_ hs
  have hl : (dirs S x y).biUnion F ⊆ D := by
    intro d he
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp he
    exact hf a ha h
  rw [sum_add_distrib,← card_biUnion hd,sum_const,smul_eq_mul,mul_one]
  exact Nat.add_le_add_right (card_le_card hl) _

theorem dirs_bound (hc : Chart S x y)
    (hg : ∀ i∈S, ∀ j∈S, ∀ k∈S, i≠j → i≠k → j≠k → wedge x y i j k ≠ 0) :
    S.card ≤ (dirs S x y).card := by
  have hm : capacity S x y (fun _ => 2) := by
    intro d _ t he
    obtain ⟨i,hi,j,hj,hne⟩ := he
    have hs : row S x y d t ⊆ {i,j} := by
      intro k hk
      have h₁ := row_along hj hi
      have h₂ := row_along hk hi
      unfold along at h₁ h₂
      by_contra hh
      simp only [mem_insert,mem_singleton,not_or] at hh
      apply hg i (row_sub _ _ _ _ _ hi) j (row_sub _ _ _ _ _ hj) k (row_sub _ _ _ _ _ hk)
        (ne_of_apply_ne x hne) (Ne.symm hh.1) (Ne.symm hh.2)
      rw [wedge,h₁,h₂]
      ring
    exact (card_le_card hs).trans card_le_two
  have hb := weighted hc hm
  rw [sum_const,smul_eq_mul] at hb
  omega

end Gauge

end Directions
