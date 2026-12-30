module

public import Lift30.Background.Orders.CotChord

/-!
# A pole on the secant joining the two neighbours of a vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Skip

open Apex Chord

variable {n j : ℕ} {p u v x y : ℂ}

/-- The last retained endpoint v has exponent j+1. Its two neighbours
will determine the secant. -/
structure Window (n j : ℕ) : Prop where
  even : Even n
  size : 8 < n
  start : 0 < j
  stop : 2*j+6 ≤ n

def left (n j : ℕ) := edge n ^ j
def centre (n j : ℕ) := edge n ^ (j+1)
def right (n j : ℕ) := edge n ^ (j+2)
def tip (n j : ℕ) := Twin.pole n (j+1)
def shift (n j : ℕ) := (1-height n)/(1-(centre n j).re)
def pole (n j : ℕ) := Moving.closer (tip n j) 1 (shift n j)

theorem half_open (h : Twin.Short n j) : j*angle n < Real.pi := by
  have hs : 2*(j : ℝ) < n := by exact_mod_cast h.stop
  have hn : (0 : ℝ) < n := by exact_mod_cast h.pos
  rw [angle,←mul_div_assoc,div_lt_iff₀ hn]
  nlinarith [Real.pi_pos]

theorem to_top (h : Twin.Short n j) : 0 < (edge n ^ j).im := by
  rw [EvenRim.pow_im]
  exact Real.sin_pos_of_pos_of_lt_pi
    (mul_pos (by exact_mod_cast h.start) (angle_pos h.pos)) (half_open h)

theorem on_chord (hv : ‖v‖ = 1) (hu : ‖u‖ = 1)
    (hd : (v*conj p).re = u.re) : Through p (v*conj u) (v*u) := by
  have h : v*conj p + p*conj v = u+conj u := by
    apply Complex.ext
    · rw [add_re,add_re,conj_re,proj_swap p v,hd]
    simp only [add_im,mul_im,conj_re,conj_im]
    ring
  unfold Through
  linear_combination v*h - p*unit_conj hv + v^2*conj p*unit_conj hu

namespace Window

theorem pos (a : Window n j) : 0 < n := by have := a.size;omega

theorem short (a : Window n j) : Twin.Short n (j+1) :=
  ⟨by omega,by have := a.stop;omega⟩

theorem hL (a : Window n j) : left n j ∈ roots n := Twin.edge_pow a.pos _
theorem hC (a : Window n j) : centre n j ∈ roots n := Twin.edge_pow a.pos _
theorem hR (a : Window n j) : right n j ∈ roots n := Twin.edge_pow a.pos _

theorem unit (a : Window n j) : ‖centre n j‖ = 1 := roots_unit a.pos a.hC
theorem above (a : Window n j) : 0 < (centre n j).im := to_top a.short

theorem hlt (a : Window n j) : (centre n j).re < height n := by
  rw [centre,pow_re,height]
  have hj : (1 : ℝ) < ↑(j+1 : ℕ) := by exact_mod_cast Nat.succ_lt_succ a.start
  have hn := angle_pos a.pos
  exact Real.cos_lt_cos_of_nonneg_of_le_pi hn.le (half_open a.short).le
    (by nlinarith)

theorem shift_bounds (a : Window n j) : 0 < shift n j ∧ shift n j < 1 := by
  have hs := (height_bounds a.size).2.1
  have h := sub_pos.mpr (a.hlt.trans hs)
  exact ⟨div_pos (sub_pos.mpr hs) h,(div_lt_one h).mpr (by linarith [a.hlt])⟩

theorem touch (a : Window n j) : Touch (pole n j) 1 :=
  Moving.closer_touch norm_one a.short.first _

theorem real (a : Window n j) : (pole n j).re = 1 := by
  simpa using (contact norm_one).mp a.touch

theorem proj (a : Window n j) : (centre n j*conj (pole n j)).re = height n := by
  have ht : (centre n j*conj (tip n j)).re = 1 := (contact a.unit).mp a.short.last
  have hn := (sub_pos.mpr (a.hlt.trans (height_bounds a.size).2.1)).ne'
  rw [pole,Moving.closer_proj,ht,map_one,mul_one,shift]
  field_simp
  ring

theorem through (a : Window n j) : Through (pole n j) (left n j) (right n j) := by
  have hu := (edge_root a.pos).norm'_eq_one a.pos.ne'
  have h := on_chord a.unit hu (a.proj.trans (edge_re n).symm)
  have hs : centre n j*conj (edge n) = left n j := by
    rw [centre,pow_succ,mul_assoc,unit_conj hu,mul_one];rfl
  rwa [hs,show centre n j*edge n = right n j by rw [right,pow_succ];rfl] at h

theorem up (a : Window n j) : 0 < (pole n j).im := by
  have h := a.proj
  rw [mul_re,conj_re,conj_im,a.real] at h
  apply pos_of_mul_pos_right _ a.above.le
  linarith [a.hlt]

theorem outside (a : Window n j) : 1 < ‖pole n j‖ := by
  have h : 1 < ‖pole n j‖^2 := by
    rw [←normSq_eq_norm_sq,normSq_apply,a.real]
    nlinarith [a.up]
  nlinarith [norm_nonneg (pole n j)]

theorem clear (a : Window n j) :
    Moving.Clear (roots n) (tip n j) (pole n j) :=
  Moving.clearer (fun _ hx => roots_unit a.pos hx) (one_mem_roots a.pos)
    a.shift_bounds.1.le a.shift_bounds.2.le

end Window

end Skip

end Directions
