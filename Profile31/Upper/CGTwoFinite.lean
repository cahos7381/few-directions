/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Upper.CGTwoJoint

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Filling every baseline size and preserving an arbitrary finite set. -/

namespace ComplexGap

namespace Two

open Fill

variable {S : Finset Chart} {q : ℂ} {n H d k : ℕ} {v : Fin d → ℂ} {W : Finset ℂ}

namespace Data

variable (D : Data S q v)

theorem finite (hq : q≠0) (hs : Left S q) (hn : 1≤n) (hH : 1≤H)
    (hw : W.card ≤ k) (hk : n^3 * D.cap n H ≤ k) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ (joint S A).card ≤
      k/n + (2*S.card*k)/H + S.card*(W.card+1)*(k/n^2) := by
  let l := D.volume n H
  have hp : 0 < l := D.volume_pos hn hH
  have hl : l ≤ k/n^2 := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0<n^2)]
    apply (Nat.mul_le_mul_right _ (D.volume_bound n H)).trans
    rw [mul_comm,←mul_assoc,←pow_succ]
    exact hk
  obtain ⟨B,hb,hB⟩ := D.many hq hs hn hH ((k-W.card)/l)
  change B.card=(k-W.card)/l*l at hb
  have hbk : B.card ≤ k-W.card := hb.trans_le (Nat.div_mul_le_self ..)
  have hbk' : B.card ≤ k := by omega
  have hU : (W ∪ B).card ≤ k := (card_union_le _ _).trans (by omega)
  obtain ⟨A,hu,ha⟩ := _root_.Infinite.exists_superset_card_eq _ k hU
  have hsu : B⊆A := Subset.trans subset_union_right hu
  have hmiss : (A \ B).card ≤ (W.card+1)*(k/n^2) := by
    have hsum := card_sdiff_add_card_eq_card hsu
    have hrem := Nat.mod_add_div' (k-W.card) l
    have hm := Nat.mod_lt (k-W.card) hp
    apply le_trans _ (Nat.mul_le_mul_left (W.card+1) hl)
    rw [Nat.succ_mul]
    have := Nat.le_mul_of_pos_right W.card hp
    omega
  have hd : edge (q*·) B ≤ k/n := by
    rw [Nat.le_div_iff_mul_le hn,mul_comm]
    exact hB.1.trans hbk'
  have ht : (residual S B q).card ≤ (2*S.card*k)/H := by
    rw [Nat.le_div_iff_mul_le hH,mul_comm]
    apply (hB.residual_le hq hs).trans
    rw [←mul_assoc,mul_comm S.card]
    exact Nat.mul_le_mul_left _ hbk'
  refine ⟨A,Subset.trans subset_union_left hu,ha,?_⟩
  apply (add_points S hsu).trans
  rw [mul_assoc S.card (W.card+1)]
  exact Nat.add_le_add ((split S B q).trans (Nat.add_le_add hd ht))
    (Nat.mul_le_mul_left _ hmiss)

theorem estimate (hq : q≠0) (hs : Left S q) (hn : 1≤n) (hH : 1≤H)
    (hw : W.card ≤ k) (hk : n^3 * D.cap n H ≤ k) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((joint S A).card:ℝ) ≤ (k:ℝ)*(1/n+2*S.card/H+S.card*(W.card+1)/(n:ℝ)^2) := by
  obtain ⟨A,hA,ha,hp⟩ := D.finite hq hs hn hH hw hk
  refine ⟨A,hA,ha,?_⟩
  have hcast : ∀ a b : ℕ, 1≤b → ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
    intro a b hb
    rw [le_div_iff₀ (by positivity : 0 < (b:ℝ))]
    exact_mod_cast Nat.div_mul_le_self a b
  apply (Nat.cast_le (α:=ℝ)).mpr hp |>.trans
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  apply (add_le_add (add_le_add (hcast k n hn) (hcast _ H hH))
    (mul_le_mul_of_nonneg_left (hcast k (n^2) (one_le_pow₀ hn)) (by positivity))).trans
  push_cast
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ring)

end Data

end Two

end ComplexGap

end Directions.Critical
