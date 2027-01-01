/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalGrid

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Propagation of the common-height row through every remaining ray pair. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

namespace Chart

variable (C : Chart)

theorem probe_grid (hr : 1 < C.r) (hj : j+1 < C.r) (h : C.Rows (j+1))
    (hu : u ∈ C.U (j+1)) (hi : i+1 < j) (hm : idx (C.U (j+1)) u ≤ 1) :
    ∃ n : ℕ, 2 * (C.b (j+1) * u + i * C.X 1) = n * C.X 1 * (1+u) := by
  have hl := C.probe_hit hr hj h hu (show i < j+1 by omega)
  have he := C.probe_bound hr hj h hu (by omega : i < j) hm (Or.inr hi)
  obtain ⟨n,hn⟩ := C.grid hr (by omega) h hl.1 hl.2.1.le he
  rw [C.probe_formula,(h i (by omega)).2.2,←mul_div_assoc,div_eq_iff
    (add_pos zero_lt_one (C.hU _ hj _ hu)).ne'] at hn
  exact ⟨n,hn⟩

theorem unit_low (hr : 1 < C.r) (hj : j+1 < C.r) (h : C.Rows (j+1))
    (hs : 3 ≤ j) (hu : u ∈ C.U (j+1)) (hm₀ : idx (C.U (j+1)) u ≤ 1) : u = 1 := by
  obtain ⟨m,hm⟩ := C.probe_grid hr hj h hu (by omega : 0+1 < j) hm₀
  obtain ⟨n,hn⟩ := C.probe_grid hr hj h hu (by omega : 1+1 < j) hm₀
  have he : ((n:ℝ) - m) * (1+u) = 2 := by
    apply mul_left_cancel₀ (C.xpos hr).ne'
    push_cast at hm hn
    linarith
  have hp := C.hU _ hj _ hu
  have hh : n = m+1 := by
    have h₁ : (m:ℝ) < n := by
      by_contra! ht
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (add_pos zero_lt_one hp).le
      linarith
    have h₂ : (n:ℝ) < m + 2 := by
      by_contra! ht
      have := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ n-m by linarith) (add_pos zero_lt_one hp).le
      linarith
    have h₁' : m < n := by exact_mod_cast h₁
    have h₂' : n < m+2 := by exact_mod_cast h₂
    omega
  rw [hh] at he
  push_cast at he
  linarith

theorem unit_next (hr : 1 < C.r) (hj : j+1 < C.r) (h : C.Rows (j+1)) (hs : 3 ≤ j) :
    C.d (j+1) = 1 ∧ C.h (j+1) = 1 := by
  have hm : idx (C.U (j+1)) (C.h (j+1)) = 0 := value_idx (C.fresh hj)
  have he := C.unit_low hr hj h hs (C.hmem hj) (by omega)
  refine ⟨?_,he⟩
  have hh := C.fresh hj
  by_contra hn
  have hi : 1 < (C.U (j+1)).card := by change 1 < C.d (j+1);omega
  obtain ⟨x,hx,hx'⟩ := exists_idx hi
  have he' := C.unit_low hr hj h hs hx hx'.le
  rw [he] at hm
  rw [he'] at hx'
  omega

theorem b_next (hr : 1 < C.r) (hj : j+1 < C.r) (h : C.Rows (j+1)) (hs : 3 ≤ j) :
    C.b (j+1) = (j+1:ℕ) * C.X 1 := by
  have hm : idx (C.U (j+1)) (C.h (j+1)) = 0 := value_idx (C.fresh hj)
  have he := C.unit_low hr hj h hs (C.hmem hj) (by omega)
  obtain ⟨n,hn⟩ := C.probe_grid hr hj h (C.hmem hj) (by omega : 0+1 < j) (by omega)
  rw [he] at hn
  push_cast at hn
  have e : C.b (j+1) = n * C.X 1 := by linarith
  have hb := C.probe_bound hr hj h (C.hmem hj) (by omega : j-1 < j) (by omega) (Or.inl hm)
  rw [C.probe_formula,he,(h (j-1) (by omega)).2.2,(h j (by omega)).2.2,
    div_le_iff₀ (by norm_num : (0:ℝ)<1+1),Nat.cast_sub (by omega : 1 ≤ j)] at hb
  have hp := C.strict _ _ (show j < j+1 by omega) hj
  rw [(h j (by omega)).2.2,e] at hp
  have hp' : j < n := by exact_mod_cast (lt_of_mul_lt_mul_right hp (C.xpos hr).le)
  have hh : ((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast hp'
  apply le_antisymm
  · push_cast at hb ⊢
    linarith
  rw [e]
  exact mul_le_mul_of_nonneg_right hh (C.xpos hr).le

theorem all_rows (hr : 1 < C.r) : C.Rows C.r := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hs : i < 5
    · exact C.initial_row hr hi hs
    cases i with
    | zero => omega
    | succ j =>
      have hh : C.Rows (j+1) := fun k hk => ih k hk (hk.trans hi)
      obtain ⟨h₁,h₂⟩ := C.unit_next hr hi hh (by omega)
      exact ⟨h₁,h₂,C.b_next hr hi hh (by omega)⟩

theorem all_up (hr : 1 < C.r) (hi : i < C.r) (hu : u ∈ C.U i) : u = 1 := by
  have hh := C.all_rows hr i hi
  exact (C.up_eq hh.1 hu (C.hmem hi)).trans hh.2.1

theorem all_down (hr : 1 < C.r) (hi : i < C.r) (hu : u ∈ C.V i) : u = 1 := by
  have hh := C.all_rows hr i hi
  have hs : C.Thin i := fun j hj => (C.all_rows hr _ (hj.trans_lt hi)).1
  exact (C.down_eq hi hh.1 hu (C.hmem' hi)).trans ((C.opposite hr hi hs).trans hh.2.1)

end Chart

end Directions.Critical
