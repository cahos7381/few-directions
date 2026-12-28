module

public import Directions.NearMinimum.MovingPoint
public import Directions.Occupancy.ConvexTriangle
public import Directions.Occupancy.ApexCount

/-!
# An open segment on a tangent for every regular polygon of order ≥ 4

Let t be the first vertex above 1 and c its real part. Points
s + (1−sc)t lie on the support at t. The interval of parameters
chosen below puts 1 inside the triangle formed by the new point, t,
and its conjugate, while preserving all the other supports.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Chord Apex

variable {a : ℕ} {P : Finset ℂ} {t x : ℂ} {c s : ℝ}

def window (c : ℝ) := Set.Ioo (2/(1+2*c)) (3/(1+3*c))
def pole (t : ℂ) (s : ℝ) := (s : ℂ) + ((1-s*t.re : ℝ) : ℂ)*t

theorem bounds (ha : 4 ≤ a) : 0 ≤ (edge a).re ∧ (edge a).re < 1 := by
  have hl : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hπ := Real.pi_pos
  have ht := angle_pos (by omega : 0 < a)
  have hu : angle a ≤ Real.pi/2 := by
    rw [angle,div_le_iff₀ (by positivity : 0 < (a : ℝ))]
    nlinarith
  rw [edge_re,height]
  have hd := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith) ht
  rw [Real.cos_zero] at hd
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith,hu⟩,hd⟩

theorem window_lt (hc : 0 ≤ c) : 2/(1+2*c) < 3/(1+3*c) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem window_spec (hc : 0 ≤ c) (hs : s ∈ window c) :
    0 < s ∧ 0 < 1-s*c ∧ 2 < s*(1+2*c) := by
  obtain ⟨hl,hu⟩ := hs
  have hp := lt_trans (by positivity : 0 < 2/(1+2*c)) hl
  rw [lt_div_iff₀ (by positivity)] at hu
  exact ⟨hp,by linarith,(div_lt_iff₀ (by positivity)).mp hl⟩

theorem pole_re (t : ℂ) (s : ℝ) : (pole t s).re = s+(1-s*t.re)*t.re := by
  simp [pole]

theorem pole_outside (hc : 0 ≤ t.re) (hc' : t.re < 1) (hs : s ∈ window t.re) :
    1 < ‖pole t s‖ := by
  obtain ⟨hp,_,hl⟩ := window_spec hc hs
  have hv : 0 < s*(1+t.re)-1 := by linarith
  have ht := mul_pos (sub_pos.mpr hc') hv
  apply lt_of_lt_of_le _ (re_le_norm _)
  rw [pole_re]
  linarith

theorem pole_inj (hc : 0 ≤ t.re) (hc' : t.re < 1) : Function.Injective (pole t) := by
  intro r s he
  have hv := congrArg Complex.re he
  rw [pole_re,pole_re] at hv
  have hp := mul_pos (sub_pos.mpr hc') (show 0 < 1+t.re by linarith)
  apply mul_left_cancel₀ hp.ne'
  linarith

theorem pole_proj (x t : ℂ) (s : ℝ) :
    (x*conj (pole t s)).re = s*x.re + (1-s*t.re)*(x*conj t).re := by
  simp [pole]
  ring

theorem pole_touch (ht : ‖t‖ = 1) (s : ℝ) : Touch (pole t s) t := by
  rw [contact ht,pole_proj,unit_conj ht,one_re]
  ring

theorem pole_support (hx : ‖x‖ = 1) (ht : ‖t‖ = 1) (hc : 0 ≤ t.re)
    (hs : s ∈ window t.re) (hle : x.re ≤ t.re) : (x*conj (pole t s)).re ≤ 1 := by
  obtain ⟨hp,hu,_⟩ := window_spec hc hs
  have hh := (abs_le.mp (projection_le hx (conj t))).2
  rw [norm_conj,ht] at hh
  rw [pole_proj]
  exact (add_le_add (mul_le_mul_of_nonneg_left hle hp.le)
    (mul_le_mul_of_nonneg_left hh hu.le)).trans (by linarith)

theorem hidden (hc : 0 ≤ t.re) (hc' : t.re < 1) (hs : s ∈ window t.re)
    (hp : pole t s ∈ P) (ht : t ∈ P) (hu : conj t ∈ P) : ¬Vertex P 1 := by
  obtain ⟨h1,_,h2⟩ := window_spec hc hs
  have h3 : 0 < 1+t.re := by linarith
  have h4 : 0 < s*(1+t.re) := by positivity
  have hn : pole t s ≠ 1 := fun he => (pole_outside hc hc' hs).ne' (by rw [he,norm_one])
  let A := 1/(s*(1+t.re))
  let B := (s*(1+2*t.re)-2)/(2*s*(1+t.re))
  let C := 1/(2*(1+t.re))
  refine three_points (A := A) (B := B) (C := C) hp ht hu hn
    (by unfold A;positivity) (by unfold B;exact div_pos (sub_pos.mpr h2) (by positivity))
    (by unfold C;positivity) ?_ ?_
  · unfold A B C
    field_simp
    ring
  apply Complex.ext
  · simp only [A,B,C,add_re,smul_re,smul_eq_mul,pole_re,conj_re,one_re]
    field_simp
    ring
  have hi : (pole t s).im = (1-s*t.re)*t.im := by simp [pole]
  simp only [A,B,C,add_im,smul_im,smul_eq_mul,hi,conj_im,one_im]
  field_simp
  ring

end Moving

end Directions
