/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalGeom

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Translated geometric lists in a geometric target. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

variable {q t e : ℝ}

theorem Geometric.jump' (h : Geometric E q) (hx : x ∈ E) (hy : y ∈ E)
    (hl : x < y) : y = q ^ (idx E y - idx E x) * x := by
  have he := idx_incr hx hl
  have hh : idx E x + (idx E y - idx E x) = idx E y := by omega
  have hr := h.jump (show idx E x + (idx E y - idx E x) < E.card by rw [hh]; exact idx_lt hy)
  rw [hh,idx_value hx,idx_value hy] at hr
  exact hr

theorem decelerate (h : Geometric V q) (he : 0 < e) (ht : 1 < t)
    (hx : x-e ∈ V) (hy : y-e ∈ V) (hz : z-e ∈ V) (h₁ : y = t*x) (h₂ : z = t*y) :
    idx V (z-e) - idx V (y-e) < idx V (y-e) - idx V (x-e) := by
  have hx' := h.pos _ hx
  have hy' := h.pos _ hy
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := by linarith
  have hxy : x-e < y-e := by nlinarith
  have hyz : y-e < z-e := by nlinarith
  have hs : (z-e) * (x-e) < (y-e) * (y-e) := by
    rw [h₂,h₁]
    have tt := sq_pos_of_ne_zero (sub_pos.mpr ht).ne'
    nlinarith [mul_pos (mul_pos he hxp) tt]
  rw [←pow_lt_pow_iff_right₀ h.grow]
  have h₃ := h.jump' hx hy hxy
  have h₄ := h.jump' hy hz hyz
  apply lt_of_mul_lt_mul_right _ hx'.le
  apply lt_of_mul_lt_mul_left _ hy'.le
  rw [h₃.symm,←mul_assoc,mul_comm (y-e) (_ ^ _),←h₄]
  exact hs

theorem gap_sequence {a : ℕ → ℕ} (h : ∀ i < m+10, a (i+2) - a (i+1) < a (i+1) - a i) :
    10*m ≤ a m := by
  have h₁ (j : ℕ) : ∀ i : ℕ, i+j ≤ m+10 → j ≤ a (i+1) - a i := by
    induction j with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ j ih =>
      intro i hi
      have h' := h i (by omega)
      have hh := ih (i+1) (by omega)
      rw [show i+1+1=i+2 by omega] at hh
      omega
  have h₂ (i : ℕ) (hi : i ≤ m) : 10*i ≤ a i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ih (by omega)
      have := h₁ 10 i (by omega)
      omega
  exact h₂ m le_rfl

theorem translated_lower {a : ℕ → ℝ} (h : Geometric V q) (he : 0 < e) (ht : 1 < t)
    (ha : ∀ i ≤ m+11, a i - e ∈ V) (hs : ∀ i < m+11, a (i+1) = t * a i) :
    10*m < V.card := by
  apply lt_of_le_of_lt _ (idx_lt (ha m (by omega)))
  apply gap_sequence (a:=fun i => idx V (a i - e))
  intro i hi
  exact decelerate h he ht (ha _ (by omega)) (ha _ (by omega)) (ha _ (by omega))
    (hs i (by omega)) (hs (i+1) (by omega))

theorem impossible_split {q₁ q₂ : ℝ} (ha : 10000 ≤ A.card)
    (hb : 0 < b)
    (ga : Geometric A q) (gv : Geometric V q₁) (gw : Geometric W q₂)
    (hv : V.card ≤ 2 * A.card) (hw : W.card ≤ 2 * A.card)
    (h₁ : ∀ a ∈ A, b*u < a → a/u-b ∈ V)
    (h₂ : ∀ a ∈ A, a < b*u → b*u/a - 1 ∈ W) : False := by
  let m := A.card / 3
  have hm : 10*m > 2 * A.card := by unfold m;omega
  let j := A.card / 2
  have hj : j < A.card := by unfold j;omega
  rcases lt_or_ge (b*u) (value A j) with hl|hl
  · apply (hm.le.trans' hv).not_gt
    apply translated_lower (m:=m) (a:=fun i => value A (j+i) / u) gv hb ga.grow
    · intro i hi
      have hi' : j+i < A.card := by unfold j m at *;omega
      apply h₁ _ (value_mem hi')
      rcases eq_or_ne i 0 with rfl|hn
      · simpa using hl
      exact hl.trans (value_lt (by omega) hi')
    intro i hi
    rw [←add_assoc,ga.step _ (by unfold j m at *;omega),mul_div_assoc]
  apply (hm.le.trans' hw).not_gt
  apply translated_lower (m:=m) (a:=fun i => b*u / value A (j-1-i)) gw zero_lt_one ga.grow
  · intro i hi
    have hi' : j-1-i < j := by unfold j m at *;omega
    exact h₂ _ (value_mem (hi'.trans hj)) ((value_lt hi' hj).trans_le hl)
  intro i hi
  have he : j-1-(i+1)+1 = j-1-i := by unfold j m at *;omega
  have hh := ga.step (j-1-(i+1)) (by unfold j m at *;omega)
  rw [he] at hh
  rw [hh,←mul_div_assoc,mul_div_mul_left _ _ (zero_lt_one.trans ga.grow).ne']

end Directions.Critical
