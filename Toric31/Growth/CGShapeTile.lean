/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGShapeWindow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Charging the shared outer shell at the selected radius, with real-valued volume control. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

open Cyclic Two

variable {D n M k j m : ℕ} {q : Fin D → ℂˣ} {S : Finset Chart} {B W : Finset ℂ}
    {p : ℝ}

theorem tile_bound (ha : Allowed S q) (hB : Inner S q j (M*n) B)
    (hM : 1≤M) (hp : (n:ℝ)*(size q (j+1)-size q j) ≤ p*size q j) (x : ℂ) :
    (n:ℝ)*(joint S (tile (levels q j) B x)).card ≤
      (p+S.card/(M:ℝ))*(size q j*B.card) := by
  let X := tile (levels q j) B x
  let Y := tile (levels q (j+1)) B x
  have hs : joint S X ⊆ (Y \ X) ∪ (outputs S X \ Y) := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    by_cases h : y∈Y
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hn⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hy,h⟩)
  have he := (card_le_card hs).trans (card_union_le _ _)
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (Nat.cast_nonneg n)).trans
  rw [Nat.cast_add,mul_add,add_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (tile_diff (levels q j) (levels q (j+1)) B x))
      (Nat.cast_nonneg n)).trans
    rw [Nat.cast_mul,card_sdiff_of_subset (incl q j),
      Nat.cast_sub (card_le_card (incl q j)),←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0<(M:ℝ)),mul_comm _ (M:ℝ),←mul_assoc]
  unfold size
  exact_mod_cast inside ha hB x

theorem many (ha : Allowed S q) (hB : Inner S q j (M*n) B) (hz : 0∈B)
    (hM : 1≤M) (hp : (n:ℝ)*(size q (j+1)-size q j) ≤ p*size q j) (a : ℕ) :
    ∃ A : Finset ℂ, A.card=a*((levels q j).card*B.card) ∧
      (n:ℝ)*(joint S A).card ≤ (p+S.card/(M:ℝ))*A.card := by
  induction a with
  | zero =>
    have hh : outputs S ∅=∅ := by ext x;simp [outputs]
    exact ⟨∅,by simp [joint,hh]⟩
  | succ a ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨x,hx,hc⟩ := fresh (fun _ h => nonzero (q:=q) (n:=j) h) hz A
    refine ⟨tile (levels q j) B x ∪ A,?_,?_⟩
    · rw [card_union_of_disjoint hx,hA,hc,Nat.succ_mul,add_comm]
    apply (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (joint_union ..)) (Nat.cast_nonneg n)).trans
    rw [card_union_of_disjoint hx,hc,Nat.cast_add,Nat.cast_add,Nat.cast_mul,mul_add,mul_add]
    exact add_le_add (tile_bound ha hB hM hp x) h

theorem fill (S : Finset Chart) (hn : 1≤n) (hp : 1≤m) (hp' : 0≤p)
    (hw : W.card≤k) (hk : m*n^2≤k)
    (h : ∀ a : ℕ, ∃ X : Finset ℂ, X.card=a*m ∧
      (n:ℝ)*(joint S X).card ≤ p*X.card) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((joint S A).card:ℝ)/k ≤ (p+S.card*((W.card:ℝ)+1)/n)/n := by
  obtain ⟨X,hx,ht⟩ := h ((k-W.card)/m)
  have hbk : X.card ≤ k-W.card := hx.trans_le (Nat.div_mul_le_self ..)
  have hU : (W ∪ X).card ≤ k := (card_union_le _ _).trans (by omega)
  obtain ⟨A,hu,ha⟩ := _root_.Infinite.exists_superset_card_eq _ k hU
  have hsu : X⊆A := Subset.trans subset_union_right hu
  have hmiss : (A \ X).card ≤ (W.card+1)*m := by
    have hsum := card_sdiff_add_card_eq_card hsu
    have hrem := Nat.mod_add_div' (k-W.card) m
    have hm := Nat.mod_lt (k-W.card) hp
    have := Nat.le_mul_of_pos_right W.card hp
    rw [Nat.succ_mul]
    omega
  have he : ((joint S A).card:ℝ) ≤ (joint S X).card+(S.card:ℝ)*((W.card+1)*m) := by
    exact_mod_cast (add_points S hsu).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left S.card hmiss) _)
  have h₁ := ht.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show X.card≤k by omega) : (X.card:ℝ)≤k) hp')
  have h₂ : (m:ℝ)*n^2 ≤ k := by exact_mod_cast hk
  have h₃ : 0<k := lt_of_lt_of_le (by positivity) hk
  refine ⟨A,Subset.trans subset_union_left hu,ha,?_⟩
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0≤(n:ℝ)^2),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤(S.card:ℝ)*(W.card+1))]

end Shape

end ComplexGap

end Directions.Critical
