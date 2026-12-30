/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuBound

/-!
# The two signs of the doubling identity
-/

@[expose] public section
noncomputable section
namespace Directions.BandGap.Lift.Fu.Doubling

def step (x : ℂ) := 2*x-1
def radius (u : ℂ) := u^2-2*u-1
def minus (u : ℂ) := 2-4*u
def bad (u : ℂ) := 3*u^4-10*u^3-2*u^2+6*u-1

theorem shifted (x a b : ℂ) (σ : ℂ ≃+* ℂ)
    (ha : σ a = 2*a^2-1) (hb : σ b = 2*b^2-1)
    (hs : (a+b)*(x^2+σ x) = 2*x*(x-1)) (ht : (1-a)*(1-b)*(x^2+σ x) = 1) :
    4*(step x)^2*((σ x)^2+σ (σ x))=(x^2+σ x)^2 ∧
      4*σ x*(σ x-1)*(step x)^2=(x^2-σ x)*(x^2-4*x+2-σ x) := by
  let D := x^2+σ x
  let S := σ a + σ b
  let H := (1-σ a)*(1-σ b)
  have hS : S*D^2 = 2*(x^2-σ x)*(x^2-4*x+2-σ x) := by
    unfold S D
    rw [ha,hb]
    linear_combination 2*((a+b)*(x^2+σ x)+2*x*(x-1)-2*(x^2+σ x))*hs - 4*(x^2+σ x)*ht
  have hH : H*D^2 = 4*(step x)^2 := by
    unfold H D step
    rw [ha,hb]
    linear_combination 4*((1+a)*(1+b)*(x^2+σ x)+1)*ht+8*hs
  have hs' := congrArg σ hs
  have ht' := congrArg σ ht
  simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,map_one] at hs' ht'
  change S*((σ x)^2+σ (σ x)) = _ at hs'
  change H*((σ x)^2+σ (σ x)) = 1 at ht'
  constructor
  · change _ = D^2
    linear_combination D^2*ht' - ((σ x)^2+σ (σ x))*hH
  have hq : S = 2*σ x*(σ x-1)*H := by
    linear_combination H*hs' - S*ht'
  linear_combination (hS-D^2*hq)/2 - σ x*(σ x-1)*hH

theorem step_map (σ : ℂ ≃+* ℂ) (x : ℂ) : σ (step x) = step (σ x) := by
  simp [step,map_ofNat]

theorem ratio_map (σ : ℂ ≃+* ℂ) (u : ℂ) : σ (radius u) = radius (σ u) := by
  simp [radius,map_ofNat]

theorem bad_map (σ : ℂ ≃+* ℂ) (u : ℂ) : σ (bad u) = bad (σ u) := by
  simp [bad,map_ofNat]

theorem minus_map (σ : ℂ ≃+* ℂ) (u : ℂ) : σ (minus u) = minus (σ u) := by
  simp [minus,map_ofNat]

def cleared (u r d : ℂ) := 32*u^2*d*(r^2-2*r*d-d^2) +
  (2*d-4*r)*(-(d*(u^2+2*u+3)+2*r)^2+16*u^2*(r+d)^2+32*u^2*d^2)

theorem cleared_value (u : ℂ) :
    cleared u (radius u) (minus u) = 128*(step u)*radius u*bad u := by
  unfold cleared radius minus step bad
  ring

theorem forced_bad (u v w : ℂ) (hv : v ≠ 0)
    (hr : radius u = minus u*v) (hr' : radius v = minus v*w)
    (hk : 32*u^2*w = (u^2+2*u+2*v+3)^2-16*u^2*(v+1)^2-32*u^2) :
    bad u = 0 := by
  have hu : step u ≠ 0 := by
    intro h
    have hh : minus u = 0 := by unfold minus; unfold step at h; linear_combination -2*h
    rw [hh,zero_mul] at hr
    have he : (7 : ℂ) = 0 := by
      unfold radius at hr
      unfold step at h
      linear_combination (2*u-3)*h - 4*hr
    norm_num at he
  have hm : minus u ≠ 0 := by
    intro h
    exact hu (by unfold step;unfold minus at h;linear_combination -h/2)
  have hn : radius u ≠ 0 := hr.trans_ne (mul_ne_zero hm hv)
  have hc : cleared u (radius u) (minus u) = 0 := by
    rw [hr]
    unfold cleared
    unfold radius minus at hr'
    linear_combination (minus u)^3*(32*u^2*hr'+(2-4*v)*hk)
  rw [cleared_value] at hc
  exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hu) hn)

theorem coprime (u v : ℂ) (hr : radius u = minus u*v)
    (hu : bad u = 0) (hv : bad v = 0) : False := by
  have hs : 3*u^8+16*u^7-232*u^6+232*u^5+790*u^4-992*u^3-256*u^2+424*u-49 = 0 := by
    have he : 3*(radius u)^4-10*(radius u)^3*minus u-2*(radius u)^2*(minus u)^2+
        6*radius u*(minus u)^3-(minus u)^4 = 0 := by
      rw [hr]
      unfold bad at hv
      linear_combination (minus u)^4*hv
    unfold radius minus at he
    linear_combination he
  unfold bad at hu
  have ht : (11294304 : ℂ) = 0 := by
    linear_combination (1153857*u^7+7070056*u^6-83725457*u^5+22074166*u^4+
        329052707*u^3-120632124*u^2-226692043*u-10549602)*hu +
      (-1153857*u^3+2930038*u^2+3203071*u-15198)*hs
  norm_num at ht

theorem positive (x a b : ℂ) (σ : ℂ ≃+* ℂ) (hd : x^2+σ x ≠ 0)
    (ha : σ a = 2*a^2-1) (hb : σ b = 2*b^2-1)
    (hs : (a+b)*(x^2+σ x) = 2*x*(x-1)) (ht : (1-a)*(1-b)*(x^2+σ x) = 1) :
    (4*x-1)*σ x = x^2 := by
  obtain ⟨h₁,h₂⟩ := shifted x a b σ ha hb hs ht
  let u := step x
  let v := step (σ x)
  let w := step (σ (σ x))
  have hu : u ≠ 0 := by
    intro he
    apply pow_ne_zero 2 hd
    rw [←h₁,show step x = 0 from he]
    ring
  have hv : v ≠ 0 := by
    unfold v
    rw [←step_map]
    exact (map_ne_zero_iff σ σ.injective).mpr hu
  have hc : (radius u - 2*v - 4*u*v) * (radius u - minus u*v) = 0 := by
    unfold radius minus u v step
    unfold step at h₂
    linear_combination -16*h₂
  rcases mul_eq_zero.mp hc with h|h
  · unfold radius u v step at h
    linear_combination -h/4
  have hr := sub_eq_zero.mp h
  have hr' : radius v = minus v*w := by
    have := congrArg σ hr
    simp only [u,v,w,map_mul,ratio_map,minus_map,step_map] at this ⊢
    exact this
  have hk : 32*u^2*w = (u^2+2*u+2*v+3)^2-16*u^2*(v+1)^2-32*u^2 := by
    unfold u v w step
    unfold step at h₁
    linear_combination 16*h₁
  have hb' := forced_bad u v w hv hr hr' hk
  have hv' : bad v = 0 := by
    have := congrArg σ hb'
    simp only [u,v,bad_map,step_map,map_zero] at this ⊢
    exact this
  exact (coprime u v hr hb' hv').elim

end Directions.BandGap.Lift.Fu.Doubling
