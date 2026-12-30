/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.Occupancy.Rigidity

/-!
# Recovering the two line directions from six cross slopes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Hidden


variable {d r s t a b c X Y Z U e p : ℝ}

/-- The three columns correspond to pairs (r,a), (s,b), (t,c) of slopes. -/
def quad (r s t a b c d : ℝ) :=
  (t-s)*(r-a)*(d-b)*(d-c) + (r-t)*(s-b)*(d-c)*(d-a) + (s-r)*(t-c)*(d-a)*(d-b)

theorem at_first (hr : r ≠ a) (hs : s ≠ t) (hb : a ≠ b) (hc : a ≠ c) :
    quad r s t a b c a ≠ 0 := by
  simp only [quad,sub_self,mul_zero,zero_mul,add_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs.symm)
    (sub_ne_zero.mpr hr)) (sub_ne_zero.mpr hb)) (sub_ne_zero.mpr hc)

theorem quad_few {V : Finset ℝ} (h : quad r s t a b c a ≠ 0)
    (he : ∀ d ∈ V, quad r s t a b c d = 0) : V.card ≤ 2 := by
  by_contra! h₀
  obtain ⟨x,y,z,hx,hy,hz,h₁,h₂,h₃⟩ := two_lt_card_iff.mp h₀
  let L := (t-s)*(r-a)
  let M := (r-t)*(s-b)
  let N := (s-r)*(t-c)
  let A := L+M+N
  let B := -(L*(b+c)+M*(c+a)+N*(a+b))
  let C := L*b*c+M*c*a+N*a*b
  have hx' (u : ℝ) : quad r s t a b c u = A*u^2+B*u+C := by
    unfold quad A B C L M N
    ring
  have hp (u) (hu : u ∈ V) : A*u^2+B*u+C=0 := by rw [←hx',he _ hu]
  obtain ⟨ha,hb,hc⟩ := Directions.Grid.quadratic_vanish h₁ h₂ h₃
    (hp _ hx) (hp _ hy) (hp _ hz)
  exact h (by rw [hx',ha,hb,hc];ring)

theorem determinant (hx : (r-e)*X=p) (hy : (s-e)*Y=p) (hz : (t-e)*Z=p) :
    (t-s)*Y*Z+(r-t)*Z*X+(s-r)*X*Y = 0 := by
  linear_combination (Z-Y)*hx + (X-Z)*hy + (Y-X)*hz

theorem recover (hn : U ≠ 0) (hx : (d-a)*U=(r-a)*X) (hy : (d-b)*U=(s-b)*Y)
    (hz : (d-c)*U=(t-c)*Z) (he : (t-s)*Y*Z+(r-t)*Z*X+(s-r)*X*Y = 0) :
    quad r s t a b c d = 0 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  calc
    _ = (t-s)*(r-a)*((d-b)*U)*((d-c)*U) + (r-t)*(s-b)*((d-c)*U)*((d-a)*U) +
        (s-r)*(t-c)*((d-a)*U)*((d-b)*U) := by unfold quad;ring
    _ = _ := by
      rw [hx,hy,hz]
      linear_combination (r-a)*(s-b)*(t-c)*he

def para (r a b : ℝ) := (r*(a+b)-2*a*b)/(2*r-a-b)

theorem recover_para (hn : U ≠ 0) (hx : (d-a)*U=(r-a)*X)
    (hy : (d-b)*U=(b-r)*X) (ha : r ≠ a) :
    d = para r a b := by
  have he : d*(2*r-a-b)=r*(a+b)-2*a*b := by
    apply mul_right_cancel₀ hn
    linear_combination (r-b)*hx + (r-a)*hy
  have hm : 2*r-a-b ≠ 0 := by
    intro h
    have h₁ : (r-a)^2=0 := by linear_combination -he/2 + (d+r-2*a)*h/2
    exact sub_ne_zero.mpr ha (sq_eq_zero_iff.mp h₁)
  exact (eq_div_iff hm).mpr he

end Directions.BandGap.Lift.Hidden
