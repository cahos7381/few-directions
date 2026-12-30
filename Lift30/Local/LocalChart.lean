module

public import Lift30.Local.LocalCross

/-!
# Finite charts of a projective clock over the field of cross-ratios

The two real clock parameters themselves need not belong to the
number field. The projective directions are given by pairs in that
field and are observed in two arbitrary finite charts.
-/

@[expose] public section
open Lift30
namespace Directions.BandGap.Lift

variable {K F L I J : Type*} [Field K] [Field F] [Field L]

def clockMinor (x y : J → K) (i j : J) : K := y i*x j - y j*x i

def clockRatio (x y : J → K) (i j k l : J) : K :=
  (clockMinor x y i k * clockMinor x y j l) / (clockMinor x y i l * clockMinor x y j k)

def ProjectiveClock (σ : K →+* F) (x y : J → K) (t : J → F) : Prop :=
  ∃ (w : J → F) (r : F), r ≠ 0 ∧ (∀ i, w i ≠ 0) ∧
    ∀ i j, (t i-t j)*(w i*w j) = r*σ (clockMinor x y i j)

variable {σ : K →+* F} {ρ : K →+* L} {x y : J → K} {t : J → F} {d : J → L}

theorem projectiveClock_of_chart {a b c e : F} (hdet : a*e-b*c ≠ 0)
    (hw : ∀ i, a*σ (x i)+b*σ (y i) ≠ 0)
    (ht : ∀ i, t i*(a*σ (x i)+b*σ (y i)) = c*σ (x i)+e*σ (y i)) :
    ProjectiveClock σ x y t := by
  refine ⟨fun i => a*σ (x i)+b*σ (y i),a*e-b*c,hdet,hw,fun i j => ?_⟩
  rw [clockMinor,map_sub,map_mul,map_mul]
  linear_combination (a*σ (x j)+b*σ (y j)) * ht i -
    (a*σ (x i)+b*σ (y i)) * ht j

theorem ProjectiveClock.map (h : ProjectiveClock σ x y t) (f : F →+* L) :
    ProjectiveClock (f.comp σ) x y (f ∘ t) := by
  obtain ⟨w,r,hr,hw,ht⟩ := h
  refine ⟨f ∘ w,f r,(map_ne_zero_iff f f.injective).mpr hr,
    fun i => (map_ne_zero_iff f f.injective).mpr (hw i),?_⟩
  intro i j
  simpa only [Function.comp_apply,RingHom.comp_apply,map_mul,map_sub] using congrArg f (ht i j)

theorem ProjectiveClock.ne_iff (h : ProjectiveClock σ x y t) (i j : J) :
    t i ≠ t j ↔ clockMinor x y i j ≠ 0 := by
  obtain ⟨w,r,hr,hw,ht⟩ := h
  rw [← sub_ne_zero,← mul_ne_zero_iff_right (mul_ne_zero (hw i) (hw j)),ht,
    mul_ne_zero_iff_left hr,map_ne_zero_iff σ σ.injective]

theorem ProjectiveClock.ne_of_ne (h : ProjectiveClock σ x y t) (h' : ProjectiveClock ρ x y d)
    {i j : J} (hij : d i ≠ d j) : t i ≠ t j :=
  (h.ne_iff i j).mpr ((h'.ne_iff i j).mp hij)

theorem ProjectiveClock.cross_ratio (h : ProjectiveClock σ x y t) (i j k l : J) :
    σ (clockRatio x y i j k l) = crossRatio (t i) (t j) (t k) (t l) := by
  obtain ⟨w,r,hr,hw,ht⟩ := h
  have h₁ (i j k l : J) :
      r^2*(σ (clockMinor x y i k)*σ (clockMinor x y j l)) =
      (w i*w j*w k*w l)*((t i-t k)*(t j-t l)) := by
    calc
      _ = (r*σ (clockMinor x y i k))*(r*σ (clockMinor x y j l)) := by ring
      _ = _ := by rw [← ht,← ht]; ring
  have hw' := mul_ne_zero (mul_ne_zero (mul_ne_zero (hw i) (hw j)) (hw k)) (hw l)
  rw [clockRatio,map_div₀,map_mul,map_mul,← mul_div_mul_left _ _ (pow_ne_zero 2 hr),
    h₁,h₁,mul_right_comm (w i*w j) (w l),mul_div_mul_left _ _ hw']
  rfl

theorem ProjectiveClock.fixed {ρ : K →+* F} {d : J → F} (h : ProjectiveClock σ x y d)
    (h' : ProjectiveClock ρ x y t)
    (hgen : Subfield.closure (clockValues (clockRatio x y)) = ⊤)
    (haff : ∃ a b : F, b ≠ 0 ∧ ∀ k, d k = a+b*t k) : σ = ρ :=
  fixed_clock_field hgen h.cross_ratio h'.cross_ratio haff

theorem ProjectiveClock.fixed_of_horizontal {ρ : K →+* F} {d : J → F}
    {v u Y Z : I → F} {E : I → I → J → Prop} {A B : F}
    (h : ProjectiveClock σ x y d) (h' : ProjectiveClock ρ x y t)
    (hgen : Subfield.closure (clockValues (clockRatio x y)) = ⊤)
    (hrig : ClockRigidity v t E)
    (hu : ∀ i j k, E i j k → u i-u j = (v i-v j)*t k)
    (hZ : ∀ i j k, E i j k → Z i-Z j = (Y i-Y j)*d k)
    (hA : A ≠ 0) (hY : ∀ i, Y i = v i*A+B)
    {i j l : I} {r s m : J} (hr : E i j r) (hs : E j l s) (hm : E l i m)
    (hv : v i ≠ v j) (hrs : t r ≠ t s) (hrm : t r ≠ t m) : σ = ρ := by
  have hZ' (i j : I) (k : J) (he : E i j k) :
      Z i/A-Z j/A = (v i-v j)*d k := by
    rw [← sub_div,hZ _ _ _ he,hY,hY,add_sub_add_right_eq_sub,div_eq_iff hA]
    ring
  have hp := hrig (fun _ => 0) (fun i => Z i/A) d (by
    simpa only [sub_self,mul_zero,sub_zero] using hZ')
  exact h.fixed h' hgen (triangle_affine hu hZ' hr hs hm hv hrs hrm
    (h.ne_of_ne h' hrs) hp)

end Directions.BandGap.Lift
