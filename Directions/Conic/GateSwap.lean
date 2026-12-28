module

public import Directions.Conic.GateInside

/-!
# Splitting a tally into contributions from the two signs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def part (g z : ℂ) (p q : ℕ) :=
  ((arc g p).filter (pairedAt (twinSet g (-1) p q) z)).card

theorem neg_twin : -x∈twinSet g (-1) p q ↔ x∈twinSet g (-1) q p := by
  rw [mem_twinSet,mem_twinSet,or_comm]
  simp only [neg_one_mul,neg_neg,neg_eq_iff_eq_neg]

theorem neg_partner : pairedAt (twinSet g (-1) p q) z (-1*x) ↔
    pairedAt (twinSet g (-1) q p) z x := by
  rw [neg_one_mul]
  constructor
  · rintro ⟨y,hy,hn,rfl⟩
    exact ⟨-y,neg_twin.mpr hy,fun h => hn (by rw [h,neg_neg]),by simp⟩
  rintro ⟨y,hy,hn,rfl⟩
  exact ⟨-y,neg_twin.mpr hy,fun h => hn (neg_inj.mp h),by simp⟩

theorem split_tally (hd : Distinct (g^2) (p+q-1)) (hg : g≠0) (hp : 0<p) (hq : 0<q) :
    tally (twinSet g (-1) p q) z=part g z p q+part g z q p := by
  have h : Disjoint (arc g p) ((arc g q).image ((-1:ℂ)*·)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
    obtain ⟨j,hj,he⟩ := mem_tile.mp hy
    exact hd.sign hg (by omega) (by omega) he.symm
  let R := pairedAt (twinSet g (-1) p q) z
  change ((arc g p ∪ (arc g q).image ((-1:ℂ)*·)).filter R).card=_
  rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _)),
    filter_image,card_image_of_injective _ (mul_right_injective₀ (neg_ne_zero.mpr one_ne_zero))]
  unfold R
  simp only [neg_partner,part]

end Turn.Shapes

end Directions
