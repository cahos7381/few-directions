/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Multiplicative.CGWulffTile

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A finite estimate with reserved baseline points at every size above the block threshold. -/

namespace ComplexGap

namespace Wulff

open scoped Topology

open Two

variable {d r n M k m : ℕ} {q : Fin d → ℂˣ} {S : Finset Chart} {W : Finset ℂ}

def cap (d r b K n : ℕ) :=
  (K*(n+b))^(d+2+r*(n+b).choose d)

def factor (d s M w n : ℝ) := d+s/M+s*(w+1)/n

theorem fill (S : Finset Chart) (hn : 1≤n) (hM : 1≤M) (hp : 1≤m)
    (hw : W.card≤k) (hk : m*n^2≤k)
    (h : ∀ j : ℕ, ∃ X : Finset ℂ, X.card=j*m ∧
      M*n*(joint S X).card ≤ (M*d+S.card)*X.card) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((joint S A).card:ℝ)/k ≤ factor d S.card M W.card n/n := by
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
  have h₁ : (M:ℝ)*n*(joint S X).card ≤ (M*d+S.card:ℝ)*k := by
    exact_mod_cast ht.trans (Nat.mul_le_mul_left _ (show X.card≤k by omega))
  have h₂ : (m:ℝ)*n^2 ≤ k := by exact_mod_cast hk
  have h₃ : 0<k := lt_of_lt_of_le (by positivity) hk
  refine ⟨A,Subset.trans subset_union_left hu,ha,?_⟩
  unfold factor
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0≤(M:ℝ)*n^2),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤(M:ℝ)*S.card*(W.card+1))]

namespace Data

variable (D : Data S q r)

def radius (D : Data S q r) := D.m+1+d

theorem radius_pos : 1≤D.radius := by unfold radius;omega

theorem bound_volume (hM : 1≤M) (n : ℕ) :
    ((levels q n).card*(D.c*(M*n))^(r*(D.m+(n+1)+d).choose d))*n^2 ≤
      cap d r D.radius (D.c*M) n := by
  let L := D.c*M*(n+D.radius)
  have hK := Nat.mul_pos D.pos hM
  have h₁ : n+d ≤ L :=
    le_trans (by unfold radius;omega : n+d ≤ n+D.radius) (Nat.le_mul_of_pos_left _ hK)
  have h₂ : D.c*(M*n) ≤ L := by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have h₃ : (levels q n).card ≤ L^d :=
    (count q n).trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left h₁ d))
  have h₄ : n≤L := (Nat.le_add_right ..).trans h₁
  have h₅ : D.m+(n+1)+d=n+D.radius := by unfold radius;omega
  rw [h₅,cap,pow_add,pow_add _ d 2,mul_right_comm]
  exact Nat.mul_le_mul (Nat.mul_le_mul h₃ (Nat.pow_le_pow_left h₄ 2)) (Nat.pow_le_pow_left h₂ _)

theorem finite (ha : Allowed S q) (hn : 1≤n) (hM : 1≤M) (hw : W.card≤k)
    (hk : cap d r D.radius (D.c*M) n≤k) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((joint S A).card:ℝ)/k ≤ factor d S.card M W.card n/n := by
  obtain ⟨B,h₀,hB,hi⟩ := D.seed n (Nat.mul_pos hM hn)
  have hp := Nat.mul_pos (card_pos.mpr ⟨_,one q n⟩) (card_pos.mpr ⟨_,h₀⟩)
  apply fill S hn hM hp hw _ (many ha hi h₀)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB)).trans
    ((D.bound_volume hM n).trans hk)

end Data

end Wulff

end ComplexGap

end Directions.Critical
