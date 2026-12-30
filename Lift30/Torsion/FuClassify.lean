/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuOrdinary
public import Lift30.Torsion.FuShiftedDual
public import Lift30.Torsion.FuEliminate

/-!
# Classification of real poles for the fourteen endpoint equality case
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu

open scoped ComplexConjugate

variable {m : ℕ} {r : ℂ} {σ : ℂ ≃+* ℂ} {V : Finset ℂ}

namespace Shifted
variable {a b c : Secant m (-1) r}

/-- For two different products with matching endpoint signs, the two
quadratic equations force both the sum and the shifted product. -/
theorem sum_product (hm : 0 < m) (hσ : Squaring m σ)
    (ha : a.same) (hb : b.same) (hc : ¬ c.same) (hne : a.value ≠ b.value) :
    let D := r^2
    let K := D^2+σ D
    (-a.value + -b.value)*K = 2*D*(D-1) ∧
    (1 - -a.value)*(1 - -b.value)*K = 1 ∧
    K*(c.value^2+(-a.value + -b.value)*c.value)+D*(D-2)=0 := by
  have h₁ := a.shifted_same hm hσ ha
  have h₂ := b.shifted_same hm hσ hb
  have h₃ := c.shifted_cross hm hσ hc
  have hs : (-a.value + -b.value)*(r^4+(σ r)^2) = 2*r^2*(r^2-1) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination -h₁ + h₂
  dsimp only
  rw [map_pow,←pow_mul]
  refine ⟨hs,?_,?_⟩
  · linear_combination -h₁ - (1+a.value)*hs
  linear_combination h₃ + c.value*hs

theorem match_two (hm : Odd m) (hp : 0 < m) (hσ : Squaring m σ)
    (hr : r ≠ 0) (ho : r^2 ≠ 1)
    (ha : a.same) (hb : b.same) (hc : ¬ c.same) (hne : a.value ≠ b.value) :
    15 ∣ m ∧ Secondary r := by
  obtain ⟨hs,ht,hq⟩ := sum_product hp hσ ha hb hc hne
  have h₁ := a.negative_angle hm (a.same_product ha)
  have h₂ := b.negative_angle hm (b.same_product hb)
  have h₃ := c.positive_angle (by rw [c.opposite_product hc,neg_neg])
  have hd : (r^2)^2 + σ (r^2) ≠ 0 := by
    intro h
    rw [h,mul_zero] at ht
    exact zero_ne_one ht
  obtain ⟨w,hw,he,hf⟩ := eliminate (r^2) (-a.value) (-b.value) c.value σ
    (pow_ne_zero 2 hr) ho hd (hσ.double hp h₁) (hσ.double hp h₂) (hσ.double hp h₃) hs ht hq
  have hg : CosineAt m w := hw.elim (fun h => h.symm ▸ h₁) (fun h => h.symm ▸ h₂)
  obtain ⟨z,hz,hw⟩ := hg
  obtain ⟨hj,hl⟩ := fifteen_dvd hp hz hw hf
  refine ⟨hl,z,hj,Or.inr ?_⟩
  rw [hw,cosine] at he
  linear_combination he

theorem opposite_two (hm : Odd m) (hp : 0 < m) (hσ : Squaring m σ)
    (hr : r ≠ 0) (ho : r^2 ≠ 1)
    (ha : ¬ a.same) (hb : ¬ b.same) (hc : c.same) (hne : a.value ≠ b.value) :
    15 ∣ m ∧ Secondary r := by
  have hn : (r⁻¹)^2 ≠ 1 := by rw [inv_pow,ne_eq,inv_eq_one];exact ho
  have ht : ¬(c.polar hr).same := fun h => (c.polar_same hr).mp h hc
  obtain ⟨hl,hq⟩ := match_two hm hp hσ (inv_ne_zero hr) hn
    ((a.polar_same hr).mpr ha) ((b.polar_same hr).mpr hb) ht (Secant.polar_value_ne hr hne)
  exact ⟨hl,Secondary.inv hr hq⟩

end Shifted

theorem Normal.secondary (g : Normal m (-1) r V) : 15 ∣ m ∧ Secondary r := by
  obtain ⟨σ,hσ⟩ := exists_galois g.odd
  obtain ⟨a,b,c,h₁,h₂,h₃⟩ := g.secants (by norm_num)
  by_cases ha : a.same
  · by_cases hb : b.same
    · by_cases hc : c.same
      · exact (Shifted.no_three g.nz g.square_off h₁ h₂ h₃ (a.shifted_same g.pos hσ ha) (b.shifted_same g.pos hσ hb)
          (c.shifted_same g.pos hσ hc)).elim
      exact Shifted.match_two g.odd g.pos hσ g.nz g.square_off ha hb hc h₁
    by_cases hc : c.same
    · exact Shifted.match_two g.odd g.pos hσ g.nz g.square_off ha hc hb h₂
    exact Shifted.opposite_two g.odd g.pos hσ g.nz g.square_off hb hc ha h₃
  by_cases hb : b.same
  · by_cases hc : c.same
    · exact Shifted.match_two g.odd g.pos hσ g.nz g.square_off hb hc ha h₃
    exact Shifted.opposite_two g.odd g.pos hσ g.nz g.square_off ha hc hb h₂
  by_cases hc : c.same
  · exact Shifted.opposite_two g.odd g.pos hσ g.nz g.square_off ha hb hc h₁
  exact (Shifted.no_three g.nz g.square_off h₁ h₂ h₃ (a.shifted_cross g.pos hσ ha) (b.shifted_cross g.pos hσ hb)
    (c.shifted_cross g.pos hσ hc)).elim


end Fu

end Directions.BandGap.Lift

