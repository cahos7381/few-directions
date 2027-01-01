/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Taper.CGTaperDBlock

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Completion to any prescribed size with finitely many marked points. -/

namespace ComplexGap

namespace TaperD

open scoped Topology

variable {A B W : Finset ℂ} {d n s k : ℕ} {q : ℂ} {v : Fin d → ℂ}

theorem extend (hs : B⊆A) (q : ℂ) (v : Fin d → ℂ) :
    (missed A q v).card ≤ (missed B q v).card + (A \ B).card := by
  have hu := missed_union q v B (A \ B)
  rw [union_sdiff_self_eq_union,union_eq_right.mpr hs] at hu
  exact hu.trans (Nat.add_le_add_left (card_filter_le _ _) _)

def rate (d s n w : ℝ) := (1+d/s)/n+(w+1)/n^2

theorem fill {m : ℕ} (hs : 1≤s) (hn : 1≤n) (hm : 1≤m) (hw : W.card≤k)
    (hk : m*n^2≤k)
    (hc : ∀ r : ℕ, ∃ B : Finset ℂ, B.card=r*m ∧ s*n*(missed B q v).card ≤ (s+d)*B.card) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((missed A q v).card:ℝ) ≤ (k:ℝ)*rate d s n W.card := by
  obtain ⟨B,hb,ht⟩ := hc ((k-W.card)/m)
  have hbk : B.card ≤ k-W.card := hb.trans_le (Nat.div_mul_le_self ..)
  have hU : (W∪B).card ≤ k := (card_union_le _ _).trans (by omega)
  obtain ⟨A,hu,ha⟩ := _root_.Infinite.exists_superset_card_eq _ k hU
  have hsu : B⊆A := Subset.trans subset_union_right hu
  have hmiss : (A \ B).card ≤ (W.card+1)*m := by
    have hsum := card_sdiff_add_card_eq_card hsu
    have hrem := Nat.mod_add_div' (k-W.card) m
    have hl := Nat.mod_lt (k-W.card) hm
    have := Nat.le_mul_of_pos_right W.card hm
    rw [Nat.succ_mul]
    omega
  have he : ((missed A q v).card:ℝ) ≤ ((missed B q v).card:ℝ)+((W.card:ℝ)+1)*m := by
    exact_mod_cast (extend hsu q v).trans (Nat.add_le_add_left hmiss _)
  have ht' : ((missed B q v).card:ℝ) ≤ (k:ℝ)*((1+d/s)/n) := by
    have he : (s:ℝ)*n*(missed B q v).card ≤ ((s:ℝ)+d)*k := by
      exact_mod_cast ht.trans (Nat.mul_le_mul_left _ (show B.card≤k by omega))
    field_simp
    linarith only [he]
  have hl : (m:ℝ) ≤ (k:ℝ)/(n:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)]
    exact_mod_cast hk
  refine ⟨A,Subset.trans subset_union_left hu,ha,?_⟩
  apply (he.trans (add_le_add ht' (mul_le_mul_of_nonneg_left hl (by positivity)))).trans
  unfold rate
  exact le_of_eq (by ring)

theorem finite (hq : q≠0) (hi : Infinite q) (v : Fin d → ℂ)
    (hs : 1≤s) (hn : 1≤n) (hw : W.card≤k) (hk : n^3 * cap d s n ≤ k) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((missed A q v).card:ℝ) ≤ (k:ℝ)*rate d s n W.card := by
  apply fill hs hn (mass_pos q v s hn) hw _ (many hq v hs (separated hq hi n))
  apply (Nat.mul_le_mul_right _ (mass_le q v hs n)).trans
  rw [show n*cap d s n*n^2=n^3*cap d s n by ring]
  exact hk

end TaperD

end ComplexGap

end Directions.Critical
