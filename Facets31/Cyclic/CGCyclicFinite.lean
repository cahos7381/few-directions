/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.CGCyclicLoss

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Disjoint translates, filling the final remainder and preserving finite marks. -/

namespace ComplexGap

namespace Cyclic

open scoped Topology

open Fill Two

variable {q : ℂ} {V W : Finset ℂ} {d n H k : ℕ} {S : Finset Chart} {v : Fin d → ℂ}
  (D : Data (targets S V) q v) (T : Start S q V)

def volume (n H : ℕ) := (levels q V n).card*(D.seed n H).card

include T in
theorem volume_pos (hn : 1≤n) (hH : 1≤H) : 0 < volume D n H :=
  Nat.mul_pos (card_pos.mpr (T.nonempty_levels hn)) (card_pos.mpr ⟨_,D.seed_zero n hH⟩)

theorem volume_bound (n H : ℕ) : volume D n H ≤ V.card*(n*D.cap n H) := by
  apply (Nat.mul_le_mul (card_levels q V n) (D.card_seed n H)).trans
  rw [mul_comm n V.card,mul_assoc]

include T in
theorem many (hH : 1≤H) (j : ℕ) :
    ∃ B : Finset ℂ, B.card=j*volume D n H ∧ Safe S q n H B := by
  induction j with
  | zero =>
    have hz : outputs S ∅ = ∅ := by ext x;simp [outputs]
    exact ⟨∅,by simp [Safe,edge,Two.residual,hz]⟩
  | succ j ih =>
    obtain ⟨B,hb,hB⟩ := ih
    obtain ⟨x,hd,he⟩ := fresh (fun _ h => T.nonzero (n:=n) h) (D.seed_zero n hH) B
    refine ⟨_,?_,(tile_safe D T x hH he).union hB hd⟩
    rw [card_union_of_disjoint hd,hb,he,Nat.succ_mul,add_comm]
    rfl

include T in
theorem finite (hn : 1≤n) (hH : 1≤H) (hw : W.card ≤ k) (hk : n^3*D.cap n H ≤ k) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ (joint S A).card ≤
      k/n + (2*S.card*k)/H + S.card*((W.card+V.card)+1)*(k/n^2) := by
  let l := volume D n H
  have hp : 0<l := volume_pos D T hn hH
  have hcap : n*D.cap n H ≤ k/n^2 := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0<n^2),mul_comm,←mul_assoc,←pow_succ]
    exact hk
  have hl : l ≤ V.card*(k/n^2) := (volume_bound D n H).trans (Nat.mul_le_mul_left _ hcap)
  obtain ⟨B,hb,hB⟩ := many D T (n:=n) hH ((k-W.card)/l)
  change B.card=(k-W.card)/l*l at hb
  have hbk : B.card ≤ k-W.card := hb.trans_le (Nat.div_mul_le_self ..)
  have hbk' : B.card ≤ k := by omega
  have hU : (W ∪ B).card ≤ k := (card_union_le _ _).trans (by omega)
  obtain ⟨A,hu,ha⟩ := _root_.Infinite.exists_superset_card_eq _ k hU
  have hsu : B⊆A := Subset.trans subset_union_right hu
  have hmiss : (A \ B).card ≤ ((W.card+V.card)+1)*(k/n^2) := by
    have hsum := card_sdiff_add_card_eq_card hsu
    have hrem := Nat.mod_add_div' (k-W.card) l
    have hm := Nat.mod_lt (k-W.card) hp
    have hpos := (Nat.mul_pos hn (D.cap_pos n hH)).trans_le hcap
    have := Nat.le_mul_of_pos_right W.card hpos
    rw [Nat.succ_mul,add_mul]
    omega
  have hd : edge (q*·) B ≤ k/n := by
    rw [Nat.le_div_iff_mul_le hn,mul_comm]
    exact hB.1.trans hbk'
  have ht : (residual S B q).card ≤ (2*S.card*k)/H := by
    rw [Nat.le_div_iff_mul_le hH,mul_comm]
    exact hB.2.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) hbk')
  refine ⟨A,Subset.trans subset_union_left hu,ha,?_⟩
  apply (add_points S hsu).trans
  rw [mul_assoc S.card ((W.card+V.card)+1)]
  exact Nat.add_le_add ((split S B q).trans (Nat.add_le_add hd ht))
    (Nat.mul_le_mul_left _ hmiss)

include T in
theorem estimate (hn : 1≤n) (hH : 1≤H) (hw : W.card ≤ k) (hk : n^3*D.cap n H ≤ k) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((joint S A).card:ℝ) ≤
        (k:ℝ)*(1/n+2*S.card/H+S.card*(((W.card+V.card:ℕ):ℝ)+1)/(n:ℝ)^2) := by
  obtain ⟨A,hA,ha,hp⟩ := finite D T hn hH hw hk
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

end Cyclic

end ComplexGap

end Directions.Critical
