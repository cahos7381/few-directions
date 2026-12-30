/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuSecantClasses
public import Lift30.Torsion.FuGolden
public import Lift30.Torsion.FuPeriods

/-!
# The ordinary layer gives the golden radii
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu

open scoped ComplexConjugate

variable {m : ℕ} {r a b c : ℂ} {V : Finset ℂ} {σ : ℂ ≃+* ℂ}

namespace Ordinary

def Plus (m : ℕ) (r : ℂ) (σ : ℂ ≃+* ℂ) (w : ℂ) : Prop :=
  CosineAt m w ∧ w*(σ r-r^2) = r^2-1

def Minus (m : ℕ) (r : ℂ) (σ : ℂ ≃+* ℂ) (w : ℂ) : Prop :=
  CosineAt m w ∧ w*(-σ r-r^2) = r^2-1

def Cross (m : ℕ) (r : ℂ) (σ : ℂ ≃+* ℂ) (w : ℂ) : Prop :=
  CosineAt m (-w) ∧ (-w)*((σ r)^2-r^4) = 2*r^2-r^4-(σ r)^2

theorem classes (hm : Odd m) (hp : 0 < m) (hσ : Squaring m σ) (u : Secant m 1 r) :
    Plus m r σ u.value ∨ Minus m r σ u.value ∨ Cross m r σ u.value := by
  by_cases h : u.same
  · have ha := u.positive_angle (u.same_product h)
    have he := u.ordinary_same hp hσ h
    rcases sq_eq_one_iff.mp u.left_square with hx|hx
    · exact Or.inl ⟨ha,by rwa [hx,one_mul] at he⟩
    exact Or.inr (Or.inl ⟨ha,by rwa [hx,neg_one_mul] at he⟩)
  exact Or.inr (Or.inr ⟨u.negative_angle hm (u.opposite_product h),u.ordinary_cross hp hσ h⟩)

theorem cover {P Q R : ℂ → Prop} (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c)
    (ha : P a ∨ Q a ∨ R a) (hb : P b ∨ Q b ∨ R b) (hc : P c ∨ Q c ∨ R c)
    (hp : ∀ u v, P u → P v → u = v)
    (hq : ∀ u v, Q u → Q v → u = v)
    (hr : ∀ u v, R u → R v → u = v) :
    ∃ u v w, P u ∧ Q v ∧ R w := by
  rcases ha with ha|ha|ha
  · rcases hb.resolve_left (fun h => h₁ (hp _ _ ha h)) with hb|hb
    · exact ⟨a,b,c,ha,hb,(hc.resolve_left (fun h => h₂ (hp _ _ ha h))).resolve_left
        (fun h => h₃ (hq _ _ hb h))⟩
    exact ⟨a,c,b,ha,(hc.resolve_left (fun h => h₂ (hp _ _ ha h))).resolve_right
      (fun h => h₃ (hr _ _ hb h)),hb⟩
  · rcases hb with hb|hb|hb
    · exact ⟨b,a,c,hb,ha,(hc.resolve_left (fun h => h₃ (hp _ _ hb h))).resolve_left
        (fun h => h₂ (hq _ _ ha h))⟩
    · exact (h₁ (hq _ _ ha hb)).elim
    exact ⟨c,a,b,hc.resolve_right (fun h => h.elim (fun h => h₂ (hq _ _ ha h))
      (fun h => h₃ (hr _ _ hb h))),ha,hb⟩
  rcases hb with hb|hb|hb
  · exact ⟨b,c,a,hb,(hc.resolve_left (fun h => h₃ (hp _ _ hb h))).resolve_right
      (fun h => h₂ (hr _ _ ha h)),ha⟩
  · exact ⟨c,b,a,hc.resolve_right (fun h => h.elim (fun h => h₃ (hq _ _ hb h))
      (fun h => h₂ (hr _ _ ha h))),hb,ha⟩
  exact (h₁ (hr _ _ ha hb)).elim

theorem triple (g : Normal m 1 r V) (hσ : Squaring m σ) :
    ∃ a b c, Plus m r σ a ∧ Minus m r σ b ∧ Cross m r σ c := by
  obtain ⟨u,v,w,h₁,h₂,h₃⟩ := g.secants (by norm_num)
  refine cover h₁ h₂ h₃ (classes g.odd g.pos hσ u) (classes g.odd g.pos hσ v)
    (classes g.odd g.pos hσ w) ?_ ?_ ?_
  · intro x y hx hy
    apply mul_right_cancel₀ _ (hx.2.trans hy.2.symm)
    intro h
    have he := hx.2
    rw [h,mul_zero] at he
    exact g.square_off (sub_eq_zero.mp he.symm)
  · intro x y hx hy
    apply mul_right_cancel₀ _ (hx.2.trans hy.2.symm)
    intro h
    have he := hx.2
    rw [h,mul_zero] at he
    exact g.square_off (sub_eq_zero.mp he.symm)
  intro x y hx hy
  apply neg_injective
  apply mul_right_cancel₀ _ (hx.2.trans hy.2.symm)
  intro h
  have he := hx.2
  rw [h,mul_zero] at he
  apply mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (pow_ne_zero 2 g.nz))
    (sub_ne_zero.mpr g.square_off)
  linear_combination he - h

end Ordinary

theorem CosineAt.three (h : CosineAt m a) (hm : 0 < m) (ha : 2*a+1=0) : 3 ∣ m := by
  obtain ⟨z,hz,he⟩ := h
  exact three_dvd hm hz he ha

theorem CosineAt.five (h : CosineAt m a) (hm : 0 < m) (ha : 4*a^2+2*a-1=0) : 5 ∣ m := by
  obtain ⟨z,hz,he⟩ := h
  exact five_dvd hm hz he ha

theorem Normal.golden (g : Normal m 1 r V) : 15 ∣ m ∧ Golden r := by
  obtain ⟨σ,hσ⟩ := exists_galois g.odd
  have hs : Squaring m σ := hσ
  obtain ⟨a,b,c,⟨ha,ha'⟩,⟨hb,hb'⟩,⟨hc,hc'⟩⟩ := Ordinary.triple g hs
  obtain ⟨hg,h₃,h₅⟩ := ordinary_algebra r a b (-c) σ g.nz g.square_off
    (hs.double g.pos ha) (hs.double g.pos hb) (hs.double g.pos hc) ha' hb' hc'
  have hd : 3 ∣ m := h₃.elim (ha.three g.pos)
    (fun h => h.elim (hb.three g.pos) (hc.three g.pos))
  have he : 5 ∣ m := h₅.elim (ha.five g.pos)
    (fun h => h.elim (hb.five g.pos) (hc.five g.pos))
  exact ⟨by omega,hg⟩


end Fu

end Directions.BandGap.Lift

