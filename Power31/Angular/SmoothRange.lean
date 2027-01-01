/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SmoothCells

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Margins in the normalized parent coordinates
-/

variable {a b n m i j t c u v w k l z y C A B N M : ℕ} {f : ℕ → ℝ}
  {p q d e g α β ρ H δ D : ℝ} {R : ℝ → ℝ} {T : Table} {P : Finset ℂ}

namespace Smooth


theorem Middle.scale (h : Middle a n b m w) : (m:ℝ)/n = 1/(2:ℝ)^32 := by
  have hm := (Nat.cast_pos (α:=ℝ)).mpr h.mid_pos
  rw [h.ratio,Nat.cast_mul,L,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem Middle.multiplier (h : Middle a n b m w) : (n:ℝ)/m = 2^32 := by
  have hm := (Nat.cast_pos (α:=ℝ)).mpr h.mid_pos
  rw [h.ratio,Nat.cast_mul,L,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem Middle.small_scale (h : Middle a n b m w) :
    ((9*w:ℕ):ℝ)/n = 1/((2:ℝ)^32*2^20) := by
  have hw := (Nat.cast_pos (α:=ℝ)).mpr h.pos
  rw [h.large,L,K]
  push_cast
  field_simp
  norm_num

theorem Middle.gap (h : Middle a n b m w) :
    3*radius < (4*(w:ℝ))/n := by
  have hw := (Nat.cast_pos (α:=ℝ)).mpr h.pos
  rw [h.large]
  push_cast
  unfold radius
  have hl := (Nat.cast_pos (α:=ℝ)).mpr L_pos
  have hk := (Nat.cast_pos (α:=ℝ)).mpr K_pos
  field_simp
  norm_num

theorem Middle.margin (h : Middle a n b m w) (hf : flat f a n ≤ radius)
    (hc : a ≤ c) (ht : c+4*w ≤ t) (ht' : t ≤ a+n) :
    rel f a n (f c)+radius < rel f a n (f t) := by
  have h₁ := abs_le.mp ((offset_flat f hc (by omega)).trans hf)
  have h₂ := abs_le.mp ((offset_flat f (by omega : a ≤ t) ht').trans hf)
  have h₃ : (c:ℝ)+4*w ≤ t := by exact_mod_cast ht
  have hn := (Nat.cast_pos (α:=ℝ)).mpr h.parent_pos
  have h₄ : (4*(w:ℝ))/n ≤ ((t:ℝ)-a)/n - ((c:ℝ)-a)/n := by
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  linarith only [h₁.2,h₂.1,h.gap,h₄]

theorem Middle.central (h : Middle a n b m w) (hf : flat f a n ≤ radius) :
    let α := rel f a n (f b)
    let β := rel f a n (f (b+m))
    α < β ∧ 1/3 ≤ α ∧ β ≤ 2/3 ∧ β-α ≤ 2*(1/2^32) := by
  intro α β
  have h₁ : 5*(a:ℝ)+2*n ≤ 5*b := by exact_mod_cast h.first
  have h₂ : 5*((b:ℝ)+m) ≤ 5*a+3*n := by exact_mod_cast h.last
  have hn := (Nat.cast_pos (α:=ℝ)).mpr h.parent_pos
  have h₃ : 2/5 ≤ ((b:ℝ)-a)/n := (le_div_iff₀ hn).mpr (by linarith only [h₁])
  have h₄ : ((b:ℝ)+m-a)/n ≤ 3/5 := (div_le_iff₀ hn).mpr (by linarith only [h₂])
  have h₅ : ((b:ℝ)+m-a)/n-((b:ℝ)-a)/n=1/(2:ℝ)^32 := by
    rw [←sub_div,show (b:ℝ)+m-a-(b-a)=m by ring,h.scale]
  have hi := h.inside
  have hl := abs_le.mp ((offset_flat f hi.left
    (by have := hi.right;omega : b ≤ a+n)).trans hf)
  have hr := abs_le.mp ((offset_flat f (hi.left.trans (Nat.le_add_right _ _)) hi.right).trans hf)
  rw [Nat.cast_add b] at hr
  have hradius : radius ≤ 1/(10*(2:ℝ)^32) := by norm_num [radius,L,K]
  unfold α β
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [h₃,h₄,h₅,hl.1,hl.2,hr.1,hr.2,hradius]

end Smooth

end Directions.BandGap.Lift.Polar
