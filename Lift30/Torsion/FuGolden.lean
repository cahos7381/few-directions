/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuRadius

/-!
# Three exceptional cosines in the ordinary layer
-/

@[expose] public section
noncomputable section

namespace Directions.BandGap.Lift.Fu

private theorem cosine_triple (a b c : ℂ) (σ : ℂ ≃+* ℂ)
    (ha : σ a = 2*a^2-1) (hb : σ b = 2*b^2-1) (hc : σ c = 2*c^2-1)
    (hs : a+b+c+1=0) :
    8*a*b*c=1 ∧ (2*a+1=0 ∨ 2*b+1=0 ∨ 2*c+1=0) := by
  have h₂ : a^2+b^2+c^2=1 := by
    have he := congrArg σ hs
    simp only [map_add,map_one,map_zero,ha,hb,hc] at he
    linear_combination he/2
  have h₄ : a^4+b^4+c^4=1/2 := by
    have he := congrArg σ h₂
    simp only [map_add,map_one,map_pow,ha,hb,hc] at he
    linear_combination he/4+h₂
  have he : a*b+b*c+c*a=0 := by
    linear_combination ((a+b+c-1)*hs - h₂)/2
  have hp : 8*a*b*c=1 := by
    linear_combination 2*(a^2+b^2+c^2+1)*h₂ - 2*h₄ - 4*(a*b+b*c+c*a)*he + 8*a*b*c*hs
  refine ⟨hp,?_⟩
  have ha' : (2*a+1)*(4*a^2+2*a-1)=0 := by
    linear_combination 8*a^2*hs - 8*a*he + hp
  have hb' : (2*b+1)*(4*b^2+2*b-1)=0 := by
    linear_combination 8*b^2*hs - 8*b*he + hp
  have hc' : (2*c+1)*(4*c^2+2*c-1)=0 := by
    linear_combination 8*c^2*hs - 8*c*he + hp
  rcases mul_eq_zero.mp ha' with h|h
  · exact Or.inl h
  rcases mul_eq_zero.mp hb' with h'|h'
  · exact Or.inr (Or.inl h')
  rcases mul_eq_zero.mp hc' with h''|h''
  · exact Or.inr (Or.inr h'')
  exact absurd (show (1:ℂ)=0 by linear_combination 4*h₂ + 2*hs - h - h' - h'') one_ne_zero

private theorem golden_of_first (r a b c : ℂ) (hs : a+b+c+1=0) (hp : 8*a*b*c=1)
    (hd : r^2*(a+b+2*a*b)=a+b) (ha : 2*a+1=0) : Golden r ∧ 4*b^2+2*b-1=0 := by
  have hbc : 4*b*c+1=0 := by linear_combination 4*b*c*ha-hp
  have hb : 4*b^2+2*b-1=0 := by linear_combination 2*b*(2*hs-ha)-hbc
  have hr : r^2-1+2*b=0 := by linear_combination (r^2*(1+2*b)-1)*ha-2*hd
  refine ⟨?_,hb⟩
  unfold Golden
  linear_combination (r^2-2-2*b)*hr+hb

private theorem exclude_last (r a b c : ℂ) (σ : ℂ ≃+* ℂ)
    (hs : a+b+c+1=0) (hp : 8*a*b*c=1)
    (hd : r^2*(a+b+2*a*b)=a+b)
    (hl : c*((σ r)^2-r^4)=2*r^2-r^4-(σ r)^2)
    (hc : 2*c+1=0) : False := by
  have hab : 4*a*b+1=0 := by linear_combination 4*a*b*hc-hp
  have he : 2*a+2*b+1=0 := by linear_combination 2*hs-hc
  have hr : 2*r^2=1 := by linear_combination (r^2-1)*he + r^2*hab - 2*hd
  have hr' := congrArg σ hr
  simp only [map_mul,map_pow,map_one,map_ofNat] at hr'
  have hu : r^2=1/2 := by linear_combination hr/2
  have hv : (σ r)^2=1/2 := by linear_combination hr'/2
  rw [show r^4 = (r^2)^2 by ring,hu,hv] at hl
  exact one_ne_zero (by linear_combination (hc-8*hl)/3 : (1:ℂ)=0)

set_option linter.unusedVariables false in
/-- A cosine from a same-sign pair has order three and the opposite same-sign
cosine has order five. The mixed pair cannot be the one of order three. -/
theorem ordinary_algebra (r a b c : ℂ) (σ : ℂ ≃+* ℂ)
    (hr : r ≠ 0) (ho : r^2 ≠ 1)
    (ha : σ a = 2*a^2-1) (hb : σ b = 2*b^2-1) (hc : σ c = 2*c^2-1)
    (hp : a*(σ r-r^2)=r^2-1) (hn : b*(-σ r-r^2)=r^2-1)
    (hl : c*((σ r)^2-r^4)=2*r^2-r^4-(σ r)^2) :
    Golden r ∧ (2*a+1=0 ∨ 2*b+1=0 ∨ 2*c+1=0) ∧
      (4*a^2+2*a-1=0 ∨ 4*b^2+2*b-1=0 ∨ 4*c^2+2*c-1=0) := by
  have h₁ : σ r-r^2 ≠ 0 := by
    intro hv
    rw [hv,mul_zero] at hp
    exact ho (sub_eq_zero.mp hp.symm)
  have h₂ : -σ r-r^2 ≠ 0 := by
    intro hv
    rw [hv,mul_zero] at hn
    exact ho (sub_eq_zero.mp hn.symm)
  have hs : a+b+c+1=0 := by
    apply (mul_eq_zero.mp (show (σ r-r^2)*(-σ r-r^2)*(a+b+c+1)=0 from ?_)).resolve_left
      (mul_ne_zero h₁ h₂)
    linear_combination -(σ r+r^2)*hp + (σ r-r^2)*hn - hl
  have hd : r^2*(a+b+2*a*b)=a+b := by linear_combination -b*hp-a*hn
  obtain ⟨hv,ht⟩ := cosine_triple a b c σ ha hb hc hs
  rcases ht with h|h|h
  · obtain ⟨hg,hb'⟩ := golden_of_first r a b c hs hv hd h
    exact ⟨hg,Or.inl h,Or.inr (Or.inl hb')⟩
  · obtain ⟨hg,ha'⟩ := golden_of_first r b a c (by linear_combination hs)
      (by linear_combination hv) (by linear_combination hd) h
    exact ⟨hg,Or.inr (Or.inl h),Or.inl ha'⟩
  exact (exclude_last r a b c σ hs hv hd hl h).elim

end Directions.BandGap.Lift.Fu
