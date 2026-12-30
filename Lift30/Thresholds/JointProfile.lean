/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.JointCore
/-!
# Simultaneous jump profiles in general position
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop.Joint

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n M t k j q p Q b : ℕ} {x y α : ℝ} {f : ℕ → ℕ}

local notation "A" => scale

theorem divide_limit (u : ℕ → ℝ) :
    LimitOf (fun i => u i / A) x ↔ LimitOf u (x*A) := by
  have hp := scale_pos.ne'
  constructor
  · rintro ⟨s,hs,h⟩
    refine ⟨s,hs,?_⟩
    simpa only [Function.comp_def,div_mul_cancel₀ _ hp] using h.mul_const A
  rintro ⟨s,hs,h⟩
  refine ⟨s,hs,?_⟩
  simpa only [Function.comp_def,mul_div_cancel_right₀ _ hp] using h.div_const A

/-- Along a progression of orders, the first height has a clipped lower endpoint. -/
theorem first_progression {Q : ℕ} (hQ : 0<Q) (b : ℕ) :
    LimitOf (fun i : ℕ => Z 2 (b+Q*i)) x ↔
      x ∈ Set.Icc (min 1 (Stair.base 2 Q b / A)) 1 := by
  have hp := scale_pos
  have hf := lawField (by norm_num [edge] : 1 ≤ edge (1+1)) (by norm_num [edge])
  have hv := hf.progression (x:=x*A) (by decide : 0<1) hQ b
  unfold Z
  rw [divide_limit (fun i : ℕ => scaledDegree (edge 2) (2*(b+Q*i))),subsequence]
  have he : (fun i : ℕ => scaledDegree (edge 2) (2*(b+Q*i))) =
      atJump 1 Q b (fun n => degree n (Arithmetic.budget (edge (1+1)) n)) := rfl
  rw [he,hv,level_formula,Nat.cast_one,div_one,Set.mem_Icc,Set.mem_Icc]
  rw [show (1:ℝ) = A/A from (div_self hp.ne').symm] -- replace the normalized endpoints
  rw [min_div_div_right hp.le, div_le_iff₀ hp,le_div_iff₀ hp]

theorem first_limit : LimitOf (Z 2) x ↔ x ∈ Set.Icc (1/2:ℝ) 1 := by
  have hp := scale_pos
  have h := first_progression (x:=x) (by decide : 0<1) 0
  rw [base_all,level_formula,Nat.cast_ofNat,
    show A / 2 / A = 1/2 by field_simp, min_eq_right (by norm_num : (1:ℝ)/2 ≤ 1)] at h
  simpa only [one_mul,zero_add] using h

def profile (x : ℝ) (q : ℕ) := min (1 / ((q:ℝ)-1)) (2*x / q)

theorem propagate (h : Five) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hx : Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x)) (q : ℕ) (hq : 2≤q) :
    Tendsto (fun i => Z q (s i)) atTop (𝓝 (profile x q)) := by
  obtain ⟨k,rfl⟩ : ∃ k, q=k+1 := ⟨q-1,by omega⟩
  have he : nextValue 1 k x = profile x (k+1) := by
    unfold nextValue profile
    push_cast
    rw [add_sub_cancel_right]
  rw [←he]
  exact transfer h (by decide : 0<1) (by omega : 1≤k) hs hx

/-- The same subsequence realizes every jump. -/
theorem simultaneous (h : Five) (g : ℕ → ℝ) :
    (∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x) ∧
      ∀ q : ℕ, 2 ≤ q → Tendsto (fun i => Z q (s i)) atTop (𝓝 (g q))) ↔
    x ∈ Set.Icc (1/2:ℝ) 1 ∧ ∀ q : ℕ, 2 ≤ q → g q = profile x q := by
  constructor
  · rintro ⟨s,hs,hx,hg⟩
    exact ⟨first_limit.mp ⟨s,hs,hx⟩,fun q hq =>
      tendsto_nhds_unique (hg q hq) (propagate h hs.tendsto_atTop hx q hq)⟩
  rintro ⟨hx,hg⟩
  obtain ⟨s,hs,hu⟩ := first_limit.mpr hx
  refine ⟨s,hs,hu,?_⟩
  intro q hq
  rw [hg q hq]
  exact propagate h hs.tendsto_atTop hu q hq

theorem progression_top (hQ : 0<Q) (b : ℕ) :
    Tendsto (fun i => b+Q*i) atTop atTop := by
  refine tendsto_atTop_mono (f:=id) ?_ tendsto_id
  intro i
  exact (Nat.le_mul_of_pos_left i hQ).trans (Nat.le_add_left ..)

/-- The arithmetic progression restricts only the first coordinate. -/
theorem simultaneous_progression (h : Five) (hQ : 0<Q) (b : ℕ) (g : ℕ → ℝ) :
    (∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun i => Z 2 (b+Q*s i)) atTop (𝓝 x) ∧
      ∀ q : ℕ, 2≤q → Tendsto (fun i => Z q (b+Q*s i)) atTop (𝓝 (g q))) ↔
    x ∈ Set.Icc (min 1 (Stair.base 2 Q b / A)) 1 ∧ ∀ q : ℕ, 2≤q → g q=profile x q := by
  constructor
  · rintro ⟨s,hs,hx,hg⟩
    have hv := (progression_top hQ b).comp hs.tendsto_atTop
    exact ⟨(first_progression hQ b).mp ⟨s,hs,hx⟩,fun q hq =>
      tendsto_nhds_unique (hg q hq) (propagate h hv hx q hq)⟩
  rintro ⟨hx,hg⟩
  obtain ⟨s,hs,hu⟩ := (first_progression hQ b).mpr hx
  refine ⟨s,hs,hu,?_⟩
  intro q hq
  rw [hg q hq]
  exact propagate h ((progression_top hQ b).comp hs.tendsto_atTop) hu q hq

theorem three_layers (h : Five) {s : ℕ → ℕ} (hs : StrictMono s)
    (hx : Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x)) :
    Tendsto (fun i => Z 3 (s i)) atTop (𝓝 (min (1/2) (2*x/3))) := by
  have hv := propagate h hs.tendsto_atTop hx 3 (by decide)
  norm_num [profile] at hv
  exact hv

end Directions.BandGap.Lift.Drop.Joint
