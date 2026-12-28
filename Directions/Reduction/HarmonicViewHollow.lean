module

public import Directions.Reduction.HarmonicViewOuter

/-!
# Disk profiles in a projected hole of the support
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace HarmonicView

open MeasureTheory Filter
open scoped Classical Topology
variable {μ ν : Measure ℂ} {v w x y z : ℂ} {r M : ℝ} {n m : ℕ}
open Frost BandGap Fekete
variable {ι : Type*} {L : Filter ι} [L.NeBot] {Q A : ι → Finset ℂ}
  {C α B : ℝ} {Λ : Measure ℂ} {p q : ℂ}

open Plex

def undo (v z : ℂ) : ℂ := ⟨z.im/v.im,z.im/v.im*v.re-z.re⟩

theorem undo_continuous (v : ℂ) : Continuous (undo v) := by
  unfold undo
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

theorem undo_view (hv : v.im≠0) (z : ℂ) : project v (undo v z) = z := by
  apply Complex.ext
  · simp [project,undo]
  · simp [project,undo,hv]

def shift (v x : ℂ) (r : ℝ) (w : ℂ) := undo v (project v x + (r:ℂ)*w)

def hollow (v x : ℂ) (r : ℝ) (y : ℂ) := (r:ℂ)/(project v x-project v y)

theorem shift_continuous (v x : ℂ) (r : ℝ) : Continuous (shift v x r) :=
  (undo_continuous v).comp (continuous_const.add (continuous_const.mul continuous_id))

theorem hollow_bound (hr : 0<r) (hs : ∀ y∈live μ, r ≤ gap v x y) :
    Bounded μ (hollow v x r) := by
  constructor
  · unfold hollow project
    fun_prop
  filter_upwards [live_ae μ] with y hy
  have ht := hs y hy
  rw [hollow,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
  exact (div_le_one (hr.trans_le ht)).mpr ht

theorem shift_gap (hv : v.im≠0) (hr : 0<r) (hs : r ≤ gap v x y)
    (hw : ‖w‖<1) :
    Real.log (gap v (shift v x r w) y) - Real.log (gap v x y) =
      Real.log ‖1+w*hollow v x r y‖ := by
  have hx : project v x - project v y ≠ 0 := norm_pos_iff.mp (hr.trans_le hs)
  have hh : ‖hollow v x r y‖ ≤ 1 := by
    rw [hollow,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (div_le_one (hr.trans_le hs)).mpr hs
  have he : project v (shift v x r w) - project v y =
      (1+w*hollow v x r y)*(project v x-project v y) := by
    rw [shift,undo_view hv,hollow]
    field_simp
    ring
  rw [Frost.gap,he,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (denominator hw hh))
    (norm_ne_zero_iff.mpr hx),Frost.gap,add_sub_cancel_right]

variable [IsFiniteMeasure μ]

theorem difference (h : Cloud L Q A μ C α B) (hv : v.im≠0) (hr : 0<r)
    (hs : ∀ y∈live μ, r ≤ gap v x y) (hw : ‖w‖<1) :
    U μ v (shift v x r w) - U μ v x = (profile μ (hollow v x r) w).re := by
  rw [(hollow_bound hr hs).profile_re hw,U,U,logValue,logValue,
    ← integral_sub (view_log h hv _) (view_log h hv _)]
  exact integral_congr_ae ((live_ae μ).mono fun y hy => shift_gap hv hr (hs y hy) hw)

end HarmonicView

end Directions
