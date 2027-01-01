/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryCommon

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! If the action is neither a pencil nor a union of two parallel
families, the excess of the common image is at least of square-root order. -/

variable {A D : Finset ℝ} {S : Finset ℂ} {r d : ℕ}

theorem common_at (hc : Cover A S D) (hd : D.card ≤ A.card+r)
    (h₀ : 1∈S) (hn : ∀ z∈S,z.re≠0)
    (hnc : ¬Collinear ℝ (S : Set ℂ)) (hs : ∃ z∈S, z.re≠1 ∧ z.re≠-1)
    (hl : 2≤d) (hm : 120*r < d*S.card) :
    A.card ≤ 10*d*r := by
  obtain ⟨B,hB,hb⟩ := triple_seed hc hd hn hnc
  obtain ⟨q,hq,hq'⟩ := scales hc hd h₀ hn hs
  have hu := Words.threshold (three_points hnc) hl hB hb hq hq' (by omega)
  exact hu.trans (by ring_nf;exact le_rfl)

theorem common_square (hc : Cover A S D) (hd : D.card ≤ A.card+r)
    (h₀ : 1∈S) (hn : ∀ z∈S,z.re≠0)
    (hnc : ¬Collinear ℝ (S : Set ℂ)) (hs : ∃ z∈S, z.re≠1 ∧ z.re≠-1) :
    A.card*S.card ≤ 1200*r^2 + 20*r*S.card := by
  have hp : 0 < S.card := card_pos.mpr ⟨_,h₀⟩
  let d := 120*r / S.card + 2
  have hl : 2 ≤ d := Nat.le_add_left _ _
  have he : 120*r < d*S.card := by
    have ht := Nat.mod_add_div (120*r) S.card
    have hs' := Nat.mod_lt (120*r) hp
    unfold d
    rw [Nat.add_mul,mul_comm _ S.card]
    omega
  have hu := common_at hc hd h₀ hn hnc hs hl he
  calc
    _ ≤ 10*d*r*S.card := Nat.mul_le_mul_right _ hu
    _ = 10*r*((120*r / S.card)*S.card)+20*r*S.card := by unfold d; ring
    _ ≤ 10*r*(120*r)+20*r*S.card :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) _
    _ = _ := by ring

theorem common_linear (hc : Cover A S D) (hd : D.card ≤ A.card+S.card)
    (h₀ : 1∈S) (hn : ∀ z∈S,z.re≠0)
    (hnc : ¬Collinear ℝ (S : Set ℂ)) (hs : ∃ z∈S, z.re≠1 ∧ z.re≠-1) :
    A.card ≤ 1210*S.card := by
  have hh := common_at hc hd h₀ hn hnc hs (by decide : 2 ≤ 121)
    (by have := three_points hnc;omega)
  exact hh

end Boundary

end Directions.Critical
