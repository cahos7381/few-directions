/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalRunGrid

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Four collinear unit pairs extend to the last spoke in finite time. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace Run

theorem unit_low (h : Run P j) (g : Front P) (e : Adjacent P j t) (hs : 3 ≤ j)
    (ha : a ∈ upper P t) (hm₀ : idx (upper P t) a ≤ 1) : a = 1 := by
  obtain ⟨m,hm⟩ := h.sample_grid g e ha (by omega : 0+1 < j) hm₀
  obtain ⟨n,hn⟩ := h.sample_grid g e ha (by omega : 1+1 < j) hm₀
  have he : ((n:ℝ) - m) * (1+a) = 2 := by
    push_cast at hm hn
    linarith
  have hp := upper_pos ha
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

theorem right_unit (h : Run P j) (g : Front P) (e : Adjacent P j t) (hs : 3 ≤ j) :
    UnitPair P t := by
  have hp := card_pos.mpr (g.up e.right)
  obtain ⟨a,ha,he⟩ := exists_idx hp
  have hh := h.unit_low g e hs ha (by omega)
  have hl : (upper P t).card ≤ 1 := by
    by_contra! hn
    obtain ⟨b,hb,he'⟩ := exists_idx hn
    have hh' := h.unit_low g e hs hb (by omega)
    rw [hh] at he
    rw [hh'] at he'
    omega
  apply g.complete_unit e (h.row j le_rfl)
  apply Eq.symm
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (hh ▸ ha)) (by rw [card_singleton];exact hl)

theorem right_next (h : Run P j) (g : Front P) (e : Adjacent P j t) (hs : 3 ≤ j) :
    t = j+1 := by
  have hp := card_pos.mpr (g.up e.right)
  obtain ⟨a,ha,he⟩ := exists_idx hp
  have hh := h.unit_low g e hs ha (by omega)
  obtain ⟨n,hn⟩ := h.sample_grid g e ha (by omega : 0+1 < j) (by omega)
  have hb := h.sample_bound g e ha (by omega : j-1 < j) (by omega) (Or.inl he)
  rw [sample_eq,hh,div_le_iff₀ (by norm_num : (0:ℝ)<1+1),Nat.cast_sub (by omega : 1 ≤ j)] at hb
  rw [hh] at hn
  push_cast at hn hb
  have h₁ : (j:ℝ) < n := by linarith [e.lt]
  have h₂ : j < n := by exact_mod_cast h₁
  have h₃ : (j:ℝ) + 1 ≤ n := by exact_mod_cast h₂
  linarith

theorem extend (h : Run P j) (g : Front P) (e : Adjacent P j t) (hs : 3 ≤ j) :
    Run P (j+1) := by
  have he := h.right_next g e hs
  have hu := h.right_unit g e hs
  rw [he] at hu e
  exact h.cons e hu

theorem bounded (h : Run P j) : j < (spokes P).card := by
  have hh : (range (j+1)).card ≤ (spokes P).card := by
    apply card_le_card_of_injOn (fun i : ℕ => (i:ℝ))
    · intro i hi
      exact (h.row i (Nat.le_of_lt_succ (mem_range.mp hi))).1.spoke_mem
    exact Nat.cast_injective.injOn
  rw [card_range] at hh
  exact hh

theorem finish (h : Run P j) (g : Front P) (hs : 3 ≤ j) :
    ∃ k : ℕ, j ≤ k ∧ Run P k ∧ ∀ t ∈ spokes P, t ≤ k := by
  let k := Nat.findGreatest (Run P) (spokes P).card
  have hk : j ≤ k := Nat.le_findGreatest h.bounded.le h
  have hg : Run P k := Nat.findGreatest_spec h.bounded.le h
  refine ⟨k,hk,hg,?_⟩
  intro t ht
  by_contra! hl
  have hmem := (hg.row k le_rfl).1.spoke_mem
  have hi : idx (spokes P) k + 1 < (spokes P).card :=
    Nat.lt_of_le_of_lt (idx_incr hmem hl) (idx_lt ht)
  have he := adjacent_values hi
  rw [idx_value hmem] at he
  have hh := hg.extend g he (by omega)
  have hf : k+1 ≤ k := Nat.le_findGreatest hh.bounded.le hh
  omega

end Run

end Directions.Critical
