module

public import Lift30.Background.Rigidity.CloseEqualClass

/-!
# Unordered missing ratios label precisely the affine classes with small vacancies
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


theorem crown_pair (hr : 1<r) (hd : 1<d) (ho : Odd d) (hz : IsPrimitiveRoot δ d) :
    Pair (crown r d δ) r d δ := (front_make hr hd ho hz).1

theorem crown_min (hr : 1<r) (hd : 1<d) (ho : Odd d) (hz : IsPrimitiveRoot δ d) :
    Attained (crown r d δ) (d+1) :=
  (crown_pair hr hd ho hz).attains hr (front_make hr hd ho hz).2

theorem crown_ratio (hr : 1<r) (hd : 1<d) (ho : Odd d)
    (hz : IsPrimitiveRoot δ d) (hb : IsPrimitiveRoot β d) :
    affineClass (crown r d δ)=affineClass (crown r d β) ↔ β=δ ∨ β=δ⁻¹ := by
  have f := crown_pair hr hd ho hz
  have h := crown_pair hr hd ho hb
  constructor
  · exact ratio_invariant f (mem_family.mpr ((pair_iff h.width hd ho hb).mp h)) (f.big hr)
  rintro (rfl|rfl)
  · rfl
  have he := f.reverse_class hr
  exact he.trans (((inverse_pair f).min_iff hr).mp ((crown_min hr hd ho hz).move he))

theorem three_ratio (ha : IsPrimitiveRoot δ 3) (hb : IsPrimitiveRoot β 3) :
    β=δ ∨ β=δ⁻¹ := by
  obtain ⟨i,hi,hi'⟩ := ha.eq_pow_of_pow_eq_one hb.pow_eq_one
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact (hb.ne_one (by decide) (hi'.symm.trans (pow_zero _))).elim
  · exact .inl (hi'.symm.trans (pow_one _))
  exact .inr (eq_inv_of_mul_eq_one_left (by rw [←hi',←pow_succ];exact ha.pow_eq_one))

def tripleArc (r : ℕ) := crown r 3 (Margin.base 3)

theorem Pair.triple (f : Pair S r 3 δ) (hr : 1<r) (h : Attained S 4) :
    affineClass S=affineClass (tripleArc r) := by
  have hz := base_prim (show 0<3 by decide)
  exact ((f.min_iff hr).mp h).trans ((crown_ratio hr f.depth f.odd f.step hz).mpr
    (three_ratio f.step hz))

end Turn.Rim

end Directions
