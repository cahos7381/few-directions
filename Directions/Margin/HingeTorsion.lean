module

public import Directions.Margin.HingeCover
public import Directions.Margin.JamisonBiquad

/-!
# Uniform bound for torsion points on a product of quadratics
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Biquad

open scoped Classical Pointwise
variable {a b c d e f D k : ℂ} {i j h : ℕ} {S : Finset (ℂ × ℂ)}

/-- Keep the factorial primorial symbolic throughout the cardinality estimates. -/
theorem majorant_exists : ∃ n : ℕ, Mann.capacity 9 = n :=
  ⟨Mann.capacity 9,rfl⟩

def majorant : ℕ := Classical.choose majorant_exists

theorem majorant_eq : Mann.capacity 9 = majorant :=
  Classical.choose_spec majorant_exists

def torusBound : ℕ := 8 * majorant * 8

theorem torsion_pairs (hh : 0 < h)
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ roots h) (hy : ∀ p ∈ S, p.2 ∈ roots h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ torusBound := by
  obtain ⟨U,hU,hs⟩ := relation_cover hh hc hf hx hy hPQ
  refine (bound_by_cover (F := fun p t => (monomial p t)⁻¹) (m:=8) hs ?_).trans ?_
  · intro t ht k _
    apply card_le_eight (b:=b) (e:=e) (k:=k⁻¹) ha hc hd hf hD
      (Nat.le_of_lt_succ t.1.isLt) (Nat.le_of_lt_succ t.2.isLt) (visible_sum ht)
    · exact fun p hp => unit_ne (roots_unit hh (hx p (mem_filter.mp hp).1))
    · exact fun p hp => unit_ne (roots_unit hh (hy p (mem_filter.mp hp).1))
    · exact fun p hp => hPQ p (mem_filter.mp hp).1
    intro p hp
    exact inv_eq_iff_eq_inv.mp (mem_filter.mp hp).2
  rw [card_visible]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hU.trans majorant_eq.le))

end Biquad

end Directions
