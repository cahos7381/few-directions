module

public import Lift30.Background.Structure.SkipPole

/-!
# Strict triangles for the vertices on the shorter arc
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Skip

open Apex Chord

variable {n j : ℕ} {p q v z : ℂ}

theorem turn_rotate (hv : ‖v‖ = 1) (x y z : ℂ) :
    turn (x*conj v) (y*conj v) (z*conj v) = turn x y z := by
  have hu := Moving.square_components hv
  simp only [turn,det,sub_re,sub_im,mul_re,mul_im,conj_re,conj_im]
  linear_combination ((y.re-x.re)*(z.im-x.im)-(y.im-x.im)*(z.re-x.re))*hu

theorem front (hp : 1 < ‖p‖) (hi : p.im < 0) (hr : p.re < 1)
    (hu : ‖z‖ = 1) (hle : z.re ≤ p.re) : 0 < turn p 1 z := by
  have hp' : (1-p.re)*(1+p.re) < p.im^2 := by
    have h : 1 < ‖p‖^2 := by nlinarith
    rw [←normSq_eq_norm_sq,normSq_apply] at h
    nlinarith
  have hs : (1-z.re)*(1+z.re) = z.im^2 := by nlinarith [Moving.square_components hu]
  have h₁ := sub_pos.mpr hr
  have h₂ := sub_pos.mpr (hle.trans_lt hr)
  have h₃ : (1-p.re)*(1+z.re) ≤ (1+p.re)*(1-z.re) := by linarith
  have h₄ : ((1-p.re)*z.im)^2 < ((-p.im)*(1-z.re))^2 := by
    calc
      _ = (1-p.re)*(1-z.re)*((1-p.re)*(1+z.re)) := by
        rw [mul_pow,←hs]
        ring
      _ ≤ (1-p.re)*(1-z.re)*((1+p.re)*(1-z.re)) :=
        mul_le_mul_of_nonneg_left h₃ (mul_pos h₁ h₂).le
      _ = (1-p.re)*(1+p.re)*(1-z.re)^2 := by ring
      _ < p.im^2*(1-z.re)^2 := mul_lt_mul_of_pos_right hp' (by positivity)
      _ = _ := by ring
  have h₅ : -((1-p.re)*z.im) < -p.im*(1-z.re) := by
    nlinarith [mul_pos (neg_pos.mpr hi) h₂]
  simp only [turn,det,sub_re,sub_im,one_re,one_im]
  linarith

theorem behind_line (hv : 0 < v.im) (ht : Touch q 1) (hs : Touch q v)
    (hu : ‖v‖ = 1) (hz : 1 < (z*conj q).re) : 0 < turn v 1 z := by
  have h : q.re = 1 := by simpa using (contact norm_one).mp ht
  have hv' := (contact hu).mp hs
  rw [mul_re,conj_re,conj_im,h] at hv' hz
  simp only [turn,det,sub_re,sub_im,one_re,one_im]
  linarith [mul_lt_mul_of_pos_left hz hv,congrArg (· * z.im) hv']

theorem on_left (hr : p.re = 1) (hi : 0 < p.im) (hz : ‖z‖ = 1)
    (hne : z ≠ 1) : 0 < turn 1 p z := by
  have hl : z.re < 1 := by simpa using Moving.dot_lt hz norm_one hne
  simp only [turn,det,sub_re,sub_im,one_re,one_im,hr]
  nlinarith


/-- The three strict inequalities are open in the pole. -/
def Inside (v p z : ℂ) : Prop :=
  0 < turn p v z ∧ 0 < turn v 1 z ∧ 0 < turn 1 p z

namespace Window

theorem turned (a : Window n j) : (pole n j*conj (centre n j)).im < 0 := by
  have h := a.proj
  rw [mul_re,conj_re,conj_im,a.real] at h
  rw [mul_im,conj_re,conj_im,a.real]
  have hh := height_bounds a.size
  have hs := mul_lt_mul_of_pos_left (a.hlt.trans hh.2.1) hh.1
  apply neg_of_mul_neg_left _ a.above.le
  linarith [congrArg (· * (centre n j).re) h,Moving.square_components a.unit]

theorem forward (a : Window n j) (hz : z ∈ roots n) (hne : z ≠ centre n j) :
    0 < turn (pole n j) (centre n j) z := by
  have hs := mul_mem_roots a.pos hz (Phase.conj_root a.pos a.hC)
  have hn : z*conj (centre n j) ≠ 1 := fun e => hne
    (mul_right_cancel₀ (unit_ne (by rw [norm_conj,a.unit])) (e.trans (unit_conj a.unit).symm))
  rw [←turn_rotate a.unit,unit_conj a.unit]
  apply front _ a.turned _ (roots_unit a.pos hs)
  · rw [proj_swap (pole n j),a.proj]
    exact max_re (by have := a.size;omega) hs hn
  · rw [norm_mul,norm_conj,a.unit,mul_one]
    exact a.outside
  rw [proj_swap (pole n j),a.proj]
  exact (height_bounds a.size).2.1

theorem inside (a : Window n j) (hz : z ∈ Moving.cap (roots n) (tip n j)) :
    Inside (centre n j) (pole n j) z := by
  obtain ⟨hz,hd⟩ := Moving.mem_cap.mp hz
  have hn : z ≠ centre n j := by
    rintro rfl
    exact hd.ne ((contact a.unit).mp a.short.last).symm
  have hn' : z ≠ 1 := by
    rintro rfl
    exact hd.ne ((contact norm_one).mp a.short.first).symm
  exact ⟨a.forward hz hn,behind_line a.above a.short.first a.short.last a.unit hd,
    on_left a.real a.up (roots_unit a.pos hz) hn'⟩

end Window

open Filter Topology

theorem Inside.open_pole (h : Inside v p z) : ∀ᶠ q in 𝓝 p, Inside v q z := by
  have h₁ : Continuous fun q : ℂ => turn q v z := by unfold turn det;fun_prop
  have h₂ : Continuous fun q : ℂ => turn 1 q z := by unfold turn det;fun_prop
  exact ((h₁.continuousAt.eventually (lt_mem_nhds h.1)).and
    (h₂.continuousAt.eventually (lt_mem_nhds h.2.2))).mono fun _ hq => ⟨hq.1,h.2.1,hq.2⟩

theorem Inside.neg {P : Finset ℂ} (h : Inside v p z) (ht : (-1 : ℂ) ∈ P)
    (hv : -v ∈ P) (hp : -p ∈ P) (hne : z ≠ 1) : ¬ Vertex P (-z) := by
  have he (x y z : ℂ) : turn (-x) (-y) (-z) = turn x y z := by
    simp only [turn,det,sub_re,sub_im,neg_re,neg_im]
    ring
  exact OpenConics.triangle ht hp hv (neg_injective.ne hne.symm)
    (by rw [he];exact h.1) (by rw [he];exact h.2.1) (by rw [he];exact h.2.2)

end Skip

end Directions
