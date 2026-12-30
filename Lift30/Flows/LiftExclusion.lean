/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftProhibition

/-!
# No positive density of separated stars along a recurrent lifted row
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap

variable {v u τ z c : ℤ → ℝ} {g : Tail.Grid ℤ} {δ : ℝ}
  {n m N B C H : ℕ} {i j a b d e : ℤ} {Q F : ℤ → ℂ}


theorem grows {A : ℕ} (h : 0 < A) : Tendsto (fun m : ℕ => A*m) atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m h) tendsto_id

theorem cap (q W B n : ℕ) : cutoff q W B * (n / cutoff q W B) ≤ 2*n+1 :=
  (Nat.mul_div_le ..).trans (by omega)

theorem power (A : ℕ) (h : 0 < m) :
    (2*(A*m)+1)^4 ≤ (2*A+1)^4*m^4 := by
  rw [← mul_pow,add_mul,one_mul,mul_assoc]
  gcongr
  omega

theorem Row.no_stars (h : Row g v u τ z c) (hδ : 0 < δ) {A : ℕ} (hA : 0 < A) :
    ∀ᶠ m in atTop, ¬Stars v z δ (A*m) m := by
  obtain ⟨J,hplot⟩ := h.plots
  obtain ⟨W,C,hW,hc⟩ := h.scope hδ
  obtain ⟨B,hB⟩ := h.regular 0 (W*A)
  let k := (2*A+1)^4
  let f := cutoff k W (2*B+1+J)
  have hf : 0 < f := Nat.succ_pos _
  have hs := h.regular.bounds hW B C f hf
  have hw := mul_pos hW hA
  have hl := (grows hA).eventually (eventually_ge_atTop (threshold k W (2*B+1+J)))
  filter_upwards [(grows hA).eventually hc,(grows hw).eventually hB,(grows hA).eventually hs,hl,
    eventually_ge_atTop (2*B+1)] with m h₁ h₂ h₃ h₄ h₅
  simp only [mul_assoc W A] at h₂
  have hu : (unusual τ c 0 B (W*(A*m))).card ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hw
    simp only [mul_assoc W A]
    exact h₂.le
  obtain ⟨Q,F,hp⟩ := hplot (W*(A*m))
  have he : Passage g v u τ z c δ (A*m) (W*(A*m)) B C (A*m/f) J Q F :=
    ⟨h,hδ,Nat.le_mul_of_pos_left _ hW,h₁,hp,h₃⟩
  have hd : 2*(W*(A*m))+1 ≤ W*(2*(A*m)+1) := by
    rw [mul_add,mul_one,mul_left_comm W 2]
    omega
  exact he.forbid hd (h₄.trans (by omega)) (cap k W (2*B+1+J) (A*m)) h₅ hu (power A (by omega))

end Directions.BandGap.Lift.Incidence
