/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuDoubling

/-!
# Eliminating the last cosine variable in the positive branch
-/

@[expose] public section
noncomputable section
namespace Directions.BandGap.Lift.Fu.Doubling

def twice (A : ℂ) := 2*A^2-1
def sumCoef (A : ℂ) := 2*(2*A^2+A-1)
def freeCoef (A : ℂ) := 4*A^2+A-3
def target (A : ℂ) := 16*A^4-8*A^3-16*A^2+8*A+1
def spare (A : ℂ) := 32*A^6-16*A^5-48*A^4+26*A^3+16*A^2-10*A+1

def slope (S P T : ℂ) := -S^3+4*S*(P+1)-T*S
def intercept (S P T R : ℂ) := -P*S^2+2*(P+1)^2-T*(P+1)+R
def result (S P T R : ℂ) := 2*(intercept S P T R)^2-S*intercept S P T R*slope S P T+
  P*(slope S P T)^2

theorem two_equations (S P T R c : ℂ) (h : 2*c^2+S*c+P=0)
    (h' : 2*(2*c^2-1)^2+T*(2*c^2-1)+R=0) : result S P T R = 0 := by
  have hc : 2*c^2-1 = -S*c-P-1 := by linear_combination h
  rw [hc] at h'
  have he : slope S P T*c+intercept S P T R=0 := by
    unfold slope intercept
    linear_combination h'-S^2*h
  unfold result
  linear_combination (slope S P T)^2*h+
    (2*intercept S P T R-2*slope S P T*c-S*slope S P T)*he

theorem factor (A : ℂ) :
    result (sumCoef A) (freeCoef A) (sumCoef (twice A)) (freeCoef (twice A)) =
      32*(A+1)^2*target A*spare A := by
  unfold result slope intercept sumCoef freeCoef twice target spare
  ring

theorem prime_to_twice (A : ℂ) (h : spare A = 0) (ht : spare (twice A) = 0) : False := by
  unfold spare at h ht
  unfold twice at ht
  have hc : (19 : ℂ) = 0 := by
    linear_combination (-172032*A^11-69632*A^10+457728*A^9+189440*A^8-437504*A^7-
        177664*A^6+178368*A^5+65248*A^4-28376*A^3-7472*A^2+1324*A+212)*h +
      (2688*A^5-256*A^4-2992*A^3+336*A^2+796*A-193)*ht
  norm_num at hc

theorem force_target (A c : ℂ) (σ : ℂ ≃+* ℂ) (hA : σ A = twice A)
    (hc : σ c = 2*c^2-1) (hq : 2*c^2+sumCoef A*c+freeCoef A=0) :
    target A = 0 := by
  have he := congrArg σ hq
  have hs : σ (sumCoef A) = sumCoef (twice A) := by simp [sumCoef,map_ofNat,hA]
  have hp : σ (freeCoef A) = freeCoef (twice A) := by simp [freeCoef,map_ofNat,hA]
  simp only [map_add,map_mul,map_pow,map_zero,map_ofNat,hs,hp,hc] at he
  have hr := two_equations _ _ _ _ _ hq he
  rw [factor] at hr
  have hne : A+1 ≠ 0 := by
    intro h
    have hh : A = -1 := eq_neg_of_add_eq_zero_left h
    rw [hh] at hA
    norm_num [twice] at hA
  have hn : spare A ≠ 0 := by
    intro h
    apply prime_to_twice A h
    simpa [spare,map_ofNat,hA] using congrArg σ h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hn)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hne))

theorem identify (x y a b c A : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hA : 2*x*(1-A)=1) (he : (4*x-1)*y=x^2)
    (hs : (a+b)*(x^2+y) = 2*x*(x-1)) (ht : (1-a)*(1-b)*(x^2+y) = 1)
    (hq : (x^2+y)*(c^2+(a+b)*c)+x*(x-2) = 0) :
    4*y*(1-A^2)=1 ∧ (A=a ∨ A=b) ∧ 2*c^2+sumCoef A*c+freeCoef A=0 := by
  have hd : x^2+y=4*x*y := by linear_combination -he
  rw [hd] at hs ht hq
  have hY : 4*y*(1-A^2)=1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination he + y*(2*x*(1+A)-1)*hA
  have hS : 2*y*(a+b)=x-1 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℂ) ≠ 0 from by norm_num) hx)
    linear_combination hs
  have hT : a+b=2*A^2+A-1 := by
    linear_combination 2*(1-A^2)*hS-(a+b)*hY+(A+1)*hA
  have hU : (1-a)*(1-b)=2*(1-A)*(1-A^2) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hx) hy)
    linear_combination ht-4*y*(1-A^2)*hA-hY
  have hf : (A-a)*(A-b)=0 := by linear_combination hU+(1-A)*hT
  refine ⟨hY,(mul_eq_zero.mp hf).imp sub_eq_zero.mp sub_eq_zero.mp,?_⟩
  have hq' : 4*y*(c^2+(a+b)*c)+x-2 = 0 := by
    apply mul_left_cancel₀ hx
    linear_combination hq
  unfold sumCoef freeCoef
  apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℂ) ≠ 0 from by norm_num) hy)
  linear_combination hq'+hS-hY-2*y*(2*c+1)*hT

end Directions.BandGap.Lift.Fu.Doubling
