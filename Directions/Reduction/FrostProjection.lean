module

public import Directions.Reduction.FrostPotential
public import Directions.Reduction.PlexComplex

/-!
# Uniform inverse distortion and the Jacobian of a nonreal projection
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Frost

open MeasureTheory Filter
open scoped Classical Topology
variable {X : Type*} {C α r t : ℝ}

open Plex

variable {T : Set ℂ} {v z x : ℂ} {D : ℝ}

def gap (v z x : ℂ) : ℝ := ‖project v z-project v x‖

def gain (v : ℂ) : ℝ := 1 + (1+|v.re|)/|v.im|

theorem gap_continuous :
    Continuous (Function.uncurry (fun y : ℂ × ℂ => gap y.1 y.2)) := by
  unfold Function.uncurry gap project
  fun_prop

theorem gap_left (v z : ℂ) : Continuous (gap v z) := by
  unfold gap project
  fun_prop

theorem gap_zero (v z : ℂ) : gap v z z = 0 := by simp [gap]

theorem gap_pos (hv : v.im≠0) (hne : z≠x) : 0<gap v z x :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (Plex.injective hv h)))

theorem gap_symm (v z x : ℂ) : gap v z x = gap v x z := norm_sub_rev ..

theorem gain_bound (hv : v.im≠0) (z x : ℂ) : ‖x-z‖≤gain v * gap v z x := by
  have he : project v x - project v z = project v (x-z) := by
    simp only [project,sub_re,sub_im,ofReal_sub]
    ring
  rw [gap_symm,gap,he]
  generalize x-z=w
  have h₁ : |w.re| * |v.im| ≤ ‖project v w‖ := by
    rw [←abs_mul]
    simpa [project] using abs_im_le_norm (project v w)
  have h₂ : |w.im| ≤ |w.re| * |v.re| + ‖project v w‖ := by
    have hs : |w.re*v.re-w.im| ≤ ‖project v w‖ := by
      simpa [project] using abs_re_le_norm (project v w)
    rw [←abs_mul]
    have hh := abs_sub (w.re*v.re) (w.re*v.re-w.im)
    rw [sub_sub_cancel] at hh
    exact hh.trans (add_le_add_right hs _)
  have h₃ : |w.re| ≤ ‖project v w‖ / |v.im| := (le_div_iff₀ (abs_pos.mpr hv)).mpr h₁
  refine (norm_le_abs_re_add_abs_im w).trans ?_
  calc
    _ ≤ ‖project v w‖ + (1+|v.re|)*|w.re| := by linarith
    _ ≤ ‖project v w‖ + (1+|v.re|)*(‖project v w‖/|v.im|) :=
      add_le_add_right (mul_le_mul_of_nonneg_left h₃ (by positivity)) _
    _ = _ := by unfold gain;ring

theorem compact_gain (ht : IsCompact T) (hn : ∀ v∈T, v.im≠0) :
    ∃ D : ℝ, 0<D ∧ ∀ v∈T, ∀ z x : ℂ, ‖x-z‖≤D*gap v z x := by
  have hc : ContinuousOn gain T := by
    unfold gain
    exact continuousOn_const.add ((continuous_const.add continuous_re.abs).continuousOn.div
      (continuous_im.abs.continuousOn) (fun v hv => abs_ne_zero.mpr (hn v hv)))
  obtain ⟨b,hb⟩ := ht.bddAbove_image hc
  exact ⟨max 1 b,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun v hv z x =>
    (gain_bound (hn v hv) z x).trans (mul_le_mul_of_nonneg_right
      ((hb (Set.mem_image_of_mem gain hv)).trans (le_max_right ..)) (norm_nonneg _))⟩

theorem log_jac (hv : v.im≠0) (A : Finset ℂ) (z : ℂ) (n : ℕ) :
    Real.log ‖jac A v z‖ / n = potential n A z (gap v z) := by
  rw [Plex.jac,gapsAt,norm_prod,Real.log_prod]
  · rfl
  exact fun x hx => (gap_pos hv (mem_erase.mp hx).1.symm).ne'

end Frost

end Directions
