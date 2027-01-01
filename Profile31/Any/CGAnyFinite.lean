/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Any.CGAnyBlock
public import Profile31.Fill.CGFillFinite

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Weighted translation loss and protected points at every prescribed cardinality. -/

namespace ComplexGap

namespace AnyFill

open Fill

variable {q : ℂ} {n H k : ℕ} {W : Finset ℂ}

def price (g : ℕ) (A : Finset ℂ) (q : ℂ) :=
  1+g*edge (·+1) A+edge (q*·) A

theorem price_one (A : Finset ℂ) (q : ℂ) : price 1 A q = Fill.cost A q := by
  simp [price,Fill.cost]

theorem finite (hq : q≠0) (hn : 1≤n) (hH : 2≤H) (hs : n^3*(digits H q n).card ≤ k)
    (hw : W.card ≤ H) :
    ∃ A : Finset ℂ, W ⊆ A ∧ A.card = k ∧ ∀ g : ℕ,
      (price g A q:ℝ) ≤ (k:ℝ)*(1/(n:ℝ)+g/(H:ℝ)+(2*g+3)/(n:ℝ)^2) := by
  let l := volume q n H
  have hW : W.card ≤ l := hw.trans (volume_lower q hn hH)
  have hp : 0 < l := (show 0<H by omega).trans_le (volume_lower q hn hH)
  have hs' : l*n^2 ≤ k := by
    apply (Nat.mul_le_mul_right _ (volume_upper q n H)).trans
    rw [mul_comm,←mul_assoc,←pow_succ]
    exact hs
  have hlk : l≤k := (Nat.le_mul_of_pos_right l (show 0<n^2 by positivity)).trans hs'
  obtain ⟨B,hb,ht,hd⟩ := many hq hn hH ((k-W.card)/l)
  change B.card=(k-W.card)/l*l at hb
  have hbk : B.card ≤ k-W.card := hb.trans_le (Nat.div_mul_le_self ..)
  have hU : (W ∪ B).card ≤ k := (card_union_le _ _).trans (by omega)
  obtain ⟨A,hu,ha⟩ := _root_.Infinite.exists_superset_card_eq _ k hU
  have hsu : B⊆A := Subset.trans subset_union_right hu
  have hmiss : (A \ B).card ≤ 2*l := by
    have hsum := card_sdiff_add_card_eq_card hsu
    have hrem := Nat.mod_add_div' (k-W.card) l
    have hl := Nat.mod_lt (k-W.card) hp
    omega
  have hd' : (edge (q*·) B:ℝ) ≤ (k:ℝ)/n := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
    exact_mod_cast hd.trans (show B.card ≤ k by omega)
  have ht' : (edge (·+1) B:ℝ) ≤ (k:ℝ)/H := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<H),mul_comm]
    exact_mod_cast ht.trans (show B.card ≤ k by omega)
  have hl : (l:ℝ) ≤ (k:ℝ)/(n:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)]
    exact_mod_cast hs'
  refine ⟨A,Subset.trans subset_union_left hu,ha,?_⟩
  intro g
  have hc : price g A q ≤ edge (q*·) B+g*edge (·+1) B+(2*g+3)*l := by
    have ha₁ := (add_points hsu (·+1)).trans (Nat.add_le_add_left hmiss _)
    have ha₂ := (add_points hsu (q*·)).trans (Nat.add_le_add_left hmiss _)
    unfold price
    nlinarith only [hp,Nat.mul_le_mul_left g ha₁,ha₂]
  have he : (price g A q:ℝ) ≤ (edge (q*·) B:ℝ) + g*edge (·+1) B + (2*g+3)*l := by
    exact_mod_cast hc
  apply he.trans
  apply (add_le_add (add_le_add hd' (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg g)))
    (mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(g:ℝ)+3 by positivity))).trans
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem simple (hq : q≠0) (hn : 1≤n) (hH : 2≤H) (hs : n^3*(digits H q n).card ≤ k)
    (hw : W.card ≤ H) :
    ∃ A : Finset ℂ, W ⊆ A ∧ A.card = k ∧
      (Fill.cost A q:ℝ) ≤ (k:ℝ)*(1/(n:ℝ)+1/(H:ℝ)+5/(n:ℝ)^2) := by
  obtain ⟨A,hA,hk,hp⟩ := finite hq hn hH hs hw
  specialize hp 1
  norm_num [price_one] at hp
  exact ⟨A,hA,hk,by simpa only [one_div] using hp⟩

end AnyFill

end ComplexGap

end Directions.Critical
