/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfReflection

/-!
# Pairing the odd components under a reflection of the circle
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {d : ℕ} {a b c r s t : ℂ}

theorem no_opposite (hd : Odd d) (ha : a∈roots d) (hb : b∈roots d) : a≠ -b := by
  rintro rfl
  have h := (mem_roots hd.pos).mp ha
  rw [hd.neg_pow,(mem_roots hd.pos).mp hb] at h
  norm_num at h

theorem nonvanishing (hc : Nat.Coprime 6 d) (hd : 0<d)
    (ha : a∈roots d) (hb : b∈roots d) (hu : a+b+c=0) (hv : a^2+b^2+c^2=0) : False := by
  have he : a^2+a*b+b^2=0 := by
    linear_combination (1/2)*hv + (1/2)*(a+b-c)*hu
  have h₃ : a^3=b^3 := by linear_combination (a-b)*he
  have h := Polar.injective_power hd (Nat.Coprime.of_dvd_left (by decide : 3∣6) hc) ha hb h₃
  rw [h] at he
  exact (mul_ne_zero (by norm_num : (3:ℂ)≠0) (pow_ne_zero 2 (unit_ne (roots_unit hd hb))))
    (by linear_combination he)

theorem matching (hc : Nat.Coprime 6 d) (hd : 0<d)
    (ha : a∈roots d) (hb : b∈roots d) (hc' : c∈roots d)
    (hr : r∈roots d) (hs : s∈roots d) (ht : t∈roots d)
    (hp : a*r=b*s) (hq : a*r=c*t) (hu : a+b+c=r+s+t) :
    (a=r ∧ b=t ∧ c=s ∧ a^2=b*c) ∨ (b=s ∧ c=r ∧ a=t ∧ b^2=c*a) ∨
    (c=t ∧ a=s ∧ b=r ∧ c^2=a*b) := by
  have h₂ := Nat.Coprime.of_dvd_left (by decide : 2∣6) hc
  obtain ⟨σ,hσ⟩ := power_galois hd h₂
  have hv := congrArg σ hu
  simp only [map_add,hσ _ ha,hσ _ hb,hσ _ hc',hσ _ hr,hσ _ hs,hσ _ ht] at hv
  have he : a*b+a*c+b*c=r*s+r*t+s*t := by
    linear_combination (1/2)*(a+b+c+r+s+t)*hu - (1/2)*hv
  have hn : a+b+c≠0 := by
    intro h
    have h' := congrArg σ h
    simp only [map_add,map_zero,hσ _ ha,hσ _ hb,hσ _ hc'] at h'
    exact nonvanishing hc hd ha hb h h'
  have hm : a*b*c=r*s*t := by
    apply mul_right_cancel₀ hn
    have h₁ : a*b*c*(r+s+t)=(a*r)*(a*b+a*c+b*c) := by
      linear_combination -(a*c)*hp - (a*b)*hq
    have h₃ : r*s*t*(a+b+c)=(a*r)*(r*s+r*t+s*t) := by
      linear_combination -(r*t)*hp - (r*s)*hq
    rw [h₃,←he,←h₁,hu]
  have hz : (a-r)*(a-s)*(a-t)=0 := by linear_combination a^2*hu - a*he + hm
  have na := unit_ne (roots_unit hd ha)
  have nb := unit_ne (roots_unit hd hb)
  have nc := unit_ne (roots_unit hd hc')
  simp only [mul_eq_zero,sub_eq_zero] at hz
  rcases hz with (har|has)|hat
  · subst r
    have hl : a^2=b*c := by
      apply mul_right_cancel₀ (show b+c≠0 by
        rw [←sub_neg_eq_add];exact sub_ne_zero.mpr (no_opposite (Nat.coprime_two_left.mp h₂) hb hc'))
      linear_combination c*hp + b*hq - b*c*hu
    left
    refine ⟨rfl,?_,?_,hl⟩
    · apply mul_left_cancel₀ nc
      linear_combination hq - hl
    apply mul_left_cancel₀ nb
    linear_combination hp - hl
  · subst s
    have h : b=r := by apply mul_left_cancel₀ na;linear_combination -hp
    have h' : c=t := by linear_combination hu - h
    exact Or.inr (Or.inr ⟨h',rfl,h,by linear_combination -hq - a*h + c*h'⟩)
  subst t
  have h : c=r := by apply mul_left_cancel₀ na;linear_combination -hq
  have h' : b=s := by linear_combination hu - h
  exact Or.inr (Or.inl ⟨h',h,rfl,by linear_combination -hp - a*h + b*h'⟩)

end Residue
end HalfFan

end Directions.BandGap.Lift

