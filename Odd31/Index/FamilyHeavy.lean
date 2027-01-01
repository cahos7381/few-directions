/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilyAxis

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {x y z u v : ℂ} {F G : PlaneMap}
  {A B A' B' : Finset ℝ} {a b q t : ℝ} {m n r s i j l : ℕ}

namespace FamilyKey

theorem axis_of_rows (r m n : ℕ) : Axis (rowModel r m n) 1 (halves m n) :=
  axis_of_model (Pos.halves _ _) (positive_row _)

theorem outside (hx : x ∈ rowModel r m n) (hn : x.im ≠ 0) :
    |x.im| = 1 ∧ ∃ a : ℤ, x.re = a := by
  rcases mem_model.mp hx with rfl|⟨a,_,rfl⟩|⟨a,_,rfl⟩|hx|hx
  · exact (hn rfl).elim
  · simp at hn
  · simp at hn
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨by simp [spoke],i,by simp [spoke]⟩
  obtain ⟨i,_,he⟩ := mem_image.mp hx
  rw [neg_eq_iff_eq_neg.mp he.symm]
  exact ⟨by simp [spoke],-(i:ℤ),by simp [spoke]⟩

theorem Match.horizontal (h : Match (rowModel r m n) (rowModel s i j) F)
    (hm : 2 ≤ m+n) : (F 1).im = 0 := by
  by_contra hn
  have hh (a : ℝ) (ha : a ∈ halves m n) : a * |(F 1).im| = 1 := by
    have hp := Pos.halves _ _ _ ha
    have hx := h.mem (arm_mem (row r) ha)
    rw [h.smul] at hx
    have he := (outside hx (by rw [smul_im,smul_eq_mul];exact mul_ne_zero hp.ne' hn)).1
    rwa [smul_im,smul_eq_mul,abs_mul,abs_of_pos hp] at he
  obtain ⟨a,ha,b,hb,he⟩ := one_lt_card.mp (show 1 < (halves m n).card by
    rw [halves_card]
    omega)
  exact he (mul_right_cancel₀ (abs_ne_zero.mpr hn) ((hh _ ha).trans (hh _ hb).symm))

theorem int_abs_lower {x : ℝ} (hx : x ≠ 0) (he : ∃ a : ℤ, x = a) : 1 ≤ |x| := by
  obtain ⟨a,rfl⟩ := he
  have hn : a ≠ 0 := by exact_mod_cast hx
  exact_mod_cast (show 1 ≤ |a| by rw [le_abs];omega)

theorem Match.stretch (h : Match (rowModel r m n) (rowModel s i j) F)
    (hr : 2 ≤ r) (he : F 1 = t • (1:ℂ)) : 1 ≤ |t| := by
  have hp : t * (F I).im ≠ 0 := by simpa [det,he] using h.det_ne
  have hn := right_ne_zero_of_mul hp
  apply int_abs_lower (left_ne_zero_of_mul hp)
  have hx : I ∈ rowModel r m n := by
    simpa only [Nat.cast_zero,show spoke 0=I from rfl] using
      rows_member m n (show 0<r by omega)
  have hy : 1+I ∈ rowModel r m n := by
    have h₁ : spoke 1=1+I := by apply Complex.ext <;> simp [spoke]
    simpa only [Nat.cast_one,h₁] using rows_member m n (show 1<r by omega)
  obtain ⟨a,ha⟩ := (outside (h.mem hx) hn).2
  obtain ⟨b,hb⟩ := (outside (h.mem hy) (by simp [h.add,he,hn])).2
  simp [h.add,he] at hb
  exact ⟨b-a,by rw [Int.cast_sub];linarith⟩

theorem Match.row_halves (h : Match (rowModel r m n) (rowModel s i j) F)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hm : 2 ≤ m+n) : halves m n = halves i j := by
  let t := (F 1).re
  have h₁ : F 1 = t • (1:ℂ) := by apply Complex.ext <;> simp [t,h.horizontal hm]
  have hp := h.stretch hr h₁
  have hn : t ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hp)
  have h₂ : F.symm 1 = t⁻¹ • (1:ℂ) := by
    rw [F.symm_apply_eq,h.smul,h₁,smul_smul,inv_mul_cancel₀ hn,one_smul]
  have hq := h.symm.stretch hs h₂
  rw [abs_inv,one_le_inv₀ (abs_pos.mpr hn)] at hq
  exact (axis_of_rows _ _ _).unique (axis_of_rows _ _ _) h h₁ (hq.antisymm hp)

theorem halves_indicator (m n i : ℕ) : (i:ℝ)+1 ∈ halves m n ↔ i<m := by
  constructor
  · intro hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨a,ha,he⟩ := mem_image.mp hx
      have h : a=i := Nat.cast_injective (add_right_cancel he)
      exact h ▸ mem_range.mp ha
    obtain ⟨a,ha,he⟩ := mem_image.mp hx
    have h : 2*a+1 = 2*i+2 := by
      exact_mod_cast (show 2*(a:ℝ)+1=2*i+2 by linarith)
    omega
  exact fun h => mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩)

theorem halves_injective (he : halves m n = halves i j) : m=i ∧ n=j := by
  have hc := congrArg Finset.card he
  rw [halves_card,halves_card] at hc
  have hh (k : ℕ) : k < m ↔ k < i := by rw [←halves_indicator m n,he,halves_indicator]
  have := hh m
  have := hh i
  omega

theorem Match.rows_heavy (h : Match (rowModel r m n) (rowModel s i j) F)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hm : 2 ≤ m+n) : r=s ∧ m=i ∧ n=j := by
  obtain ⟨h₁,h₂⟩ := halves_injective (h.row_halves hr hs hm)
  have hc := h.card
  rw [rows_card,rows_card] at hc
  omega

end FamilyKey

end Directions.Critical
