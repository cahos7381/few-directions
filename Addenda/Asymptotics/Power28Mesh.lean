module

public import Addenda.Asymptotics.Power28Cover

/-!
# Matching angular mesh scales to spatial power counts
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {P G : Finset ℂ} {B ρ α : ℝ} {b j H n : ℕ}

def divisor (j : ℕ) := (2:ℕ)^(2^j)

theorem divisor_pos (j : ℕ) : 0 < divisor j := by unfold divisor; positivity

theorem divisor_mono : Monotone divisor :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem divisor_big (j : ℕ) : 2^j ≤ divisor j :=
  Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le

structure MeshFit (B ρ α : ℝ) (H : ℕ) : Prop where
  low : 1 ≤ 8*B
  power : 0 < α
  pos : 0 < ρ
  small : ρ < 1
  fine : ρ ≤ ((2:ℝ)^(8*H))⁻¹
  mass : (8*B*ρ)^α ≤ ((2:ℝ)^16)⁻¹

theorem mesh_choice (hB : 1 ≤ 8*B) (ha : 0 < α) (H : ℕ) :
    ∃ ρ, MeshFit B ρ α H := by
  have hB' : 0 < 8*B := zero_lt_one.trans_le hB
  let M := ((2:ℝ)^16)⁻¹
  have hM : 0 < M := by unfold M; positivity
  let ρ := min (min (1/2) ((2:ℝ)^(8*H))⁻¹) (M^α⁻¹/(8*B))
  have hp : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hB,ha,hp,?_,(min_le_left _ _).trans (min_le_right _ _),?_⟩
  · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  · have hh := (le_div_iff₀ hB').mp (show ρ ≤ M^α⁻¹/(8*B) from min_le_right _ _)
    rw [mul_comm ρ] at hh
    have hm := Real.rpow_le_rpow (mul_pos hB' hp).le hh ha.le
    rw [← Real.rpow_mul hM.le,inv_mul_cancel₀ ha.ne',Real.rpow_one] at hm
    exact hm

theorem MeshFit.mass_at (h : MeshFit B ρ α H) (j : ℕ) :
    (divisor (j+1):ℝ)^8 * (8*mesh ρ j*B)^α ≤ 1 := by
  let m := (2:ℕ)^j
  have hB := zero_lt_one.trans_le h.low
  have hp := h.pos
  have hm : 8*mesh ρ j*B ≤ (8*B*ρ)^m := by
    rw [mul_pow]
    change 8*ρ^m*B ≤ _
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h.low (show m ≠ 0 by unfold m; positivity))
      (by positivity)
  have hB' : 0 < B := by linarith
  have hh := Real.rpow_le_rpow
    (show 0 ≤ 8*mesh ρ j*B by unfold mesh; positivity) hm h.power.le
  rw [← Real.rpow_natCast_mul (mul_pos hB hp).le,mul_comm (m:ℝ) α,Real.rpow_mul_natCast (mul_pos hB hp).le] at hh
  have ha := hh.trans (pow_le_pow_left₀ (by positivity) h.mass _)
  have he : (divisor (j+1):ℝ)^8 = ((2:ℝ)^16)^m := by
    unfold divisor m
    push_cast
    rw [← pow_mul,← pow_mul,pow_succ]
    congr 1
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left ha (by positivity)).trans
  rw [inv_pow,mul_inv_cancel₀ (by positivity)]

theorem MeshFit.bottom (h : MeshFit B ρ α H) (hn : 0 < n) (hj : n < (divisor j)^8) :
    mesh ρ j ≤ ((n:ℝ)^H)⁻¹ := by
  have hh := pow_le_pow_left₀ h.pos.le h.fine (2^j)
  rw [inv_pow] at hh
  apply hh.trans
  apply inv_anti₀ (by positivity)
  have he : ((2:ℝ)^(8*H))^(2^j) = ((divisor j:ℝ)^8)^H := by
    unfold divisor
    push_cast
    rw [← pow_mul,← pow_mul,← pow_mul]
    congr 1
    ring
  rw [he]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj.le) _

def concentrated (P : Finset ℂ) (ρ : ℝ) (b j : ℕ) :=
  if (divisor j)^8 ≤ P.card then thick P b (mesh ρ j) (divisor j) else ∅

theorem concentrated_sub (P : Finset ℂ) (ρ : ℝ) (b j : ℕ) :
    concentrated P ρ b j ⊆ popular P b := by
  unfold concentrated
  split
  · exact filter_subset _ _
  exact empty_subset _

theorem free_at {d : ℂ} (hd : d ∈ popular P b)
    (h : d ∉ concentrated P ρ b j) (hj : (divisor j)^8 ≤ P.card) :
    divisor j*(node (popular P b) (mesh ρ j) d).card ≤ P.card := by
  unfold concentrated at h
  rw [ite_eq_left hj] at h
  exact (lt_of_not_ge fun hh => h (mem_filter.mpr ⟨hd,hh⟩)).le

end Directions.BandGap.Escape28.Power28

