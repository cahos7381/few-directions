module

public import Directions.Conic.RimSpectrumCases

/-!
# The exact first obstruction and every direction count in the critical band
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace RimSpectrum

open scoped Classical Pointwise
open Wiring Wiring.Sectors Turn Turn.Petals Jet Corners
variable {n m h : ℕ} {P A : Finset ℂ} {p g : ℂ} {F : PlaneMap}

/-- Least potential layer order, grouped in runs of lengths one and three. -/
def firstOrder (n : ℕ) := 2*(n/4) + min 1 (n%4)

/-- General position and the conic criterion are on the left side only. -/
theorem classification (hn : 2000≤P.card) (hm : 5*m≤8*P.card) :
    (General P ∧ Chief P 2 ∧ (lines P).card=m ∧ ¬fits P) ↔
      ∃ h, m=3*h ∧ (Circular P h ∨ Central P h) := by
  constructor
  · rintro ⟨hg,hc,rfl,hf⟩
    exact obstruction hg hn hm hc hf
  rintro ⟨h,rfl,hq|hq⟩
  · obtain ⟨-,he,hl,hf⟩ := circular_info hn hm hq
    exact ⟨he.general,principal_ellipse he,hl,hf⟩
  obtain ⟨-,hg,-,hc,hl,hf⟩ := central_info hn hm hq
  exact ⟨hg,hc,hl,fun ht => hf (conic_of_fits (by omega) ht)⟩

theorem first_iff : firstOrder n ≤ h ↔ n≤2*h ∨ (n=2*h+1 ∧ Odd h) := by
  rw [Nat.odd_iff,firstOrder]
  omega

theorem first_bounds (hn : 2000≤n) :
    5*(3*firstOrder n) ≤ 8*n ∧ 3*n≤2*(3*firstOrder n)+3 ∧ 2*(3*firstOrder n)≤3*n+3 := by
  unfold firstOrder
  omega

theorem divisor_lower (hn : 2000≤P.card) (hm : 5*(lines P).card≤8*P.card)
    (hg : General P) (hc : Chief P 2) (hf : ¬fits P) :
    3∣(lines P).card ∧ 3*firstOrder P.card ≤ (lines P).card := by
  obtain ⟨h,hl,hq⟩ := obstruction hg hn hm hc hf
  refine ⟨⟨h,hl⟩,?_⟩
  rw [hl] at hm ⊢
  apply Nat.mul_le_mul_left
  rw [first_iff]
  rcases hq with ha|ha
  · exact .inl (circular_info hn hm ha).1
  have := (central_info hn hm ha).1
  exact or_iff_not_imp_left.mpr fun _ => ⟨by omega,ha.1⟩

theorem whole_model (ho : Odd h) (hh : 3≤h) :
    General (model h) ∧ Chief (model h) 2 ∧ (lines (model h)).card=3*h ∧ ¬fits (model h) := by
  obtain ⟨ha,hg,-,hl,he⟩ := model_spec hh ho
  have hc : EllipseOrCentre (model h) := by
    refine ⟨AffineEquiv.refl _ _, fun x hx => ?_⟩
    exact (mem_insert.mp hx).imp_right (rim_unit ho.pos)
  exact ⟨hg,principal hc,hl,fun hf => he (conic_of_fits (by omega) hf)⟩

theorem realize (hn : 2000≤n) (hm : 5*(3*h)≤8*n) (hh : firstOrder n ≤ h) :
    ∃ P : Finset ℂ, P.card=n ∧ General P ∧ Chief P 2 ∧ (lines P).card=3*h ∧ ¬fits P := by
  rcases first_iff.mp hh with h₀|⟨h₀,ho⟩
  · have hk : ∃ p, Nat.Prime p ∧ Odd p ∧ p∣3*h ∧ 2*n≤3*h+3*h/p :=
      ⟨3,by decide,by decide,dvd_mul_right ..,by omega⟩
    obtain ⟨P,ha,he,hl,hf⟩ := (jamison_ellipse_obstruction (by omega) (by omega)).mpr hk
    exact ⟨P,ha,he.general,principal_ellipse he,hl,by unfold fits;rw [hl];exact hf⟩
  exact ⟨model h,(card_model ho.pos ho).trans h₀.symm,whole_model ho (by omega)⟩

theorem spectrum (hn : 2000≤n) (hm : 5*m≤8*n) :
    (∃ P : Finset ℂ, P.card=n ∧ General P ∧ Chief P 2 ∧ (lines P).card=m ∧ ¬fits P) ↔
      3∣m ∧ 3*firstOrder n ≤ m := by
  constructor
  · rintro ⟨P,rfl,hg,hc,rfl,hf⟩
    exact divisor_lower hn hm hg hc hf
  rintro ⟨⟨h,rfl⟩,hl⟩
  exact realize hn hm (by omega)

end RimSpectrum

end Directions
