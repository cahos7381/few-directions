module

public import Directions.Conic.FormOne

/-!
# Squaring separates all relevant powers up to sign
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


theorem Distinct.weaken (hd : Distinct (g^2) k) : Distinct g k := by
  intro i hi hl he
  apply hd _ hi hl
  rw [←pow_mul,mul_comm,pow_mul,he,one_pow]

theorem Distinct.sign (hd : Distinct (g^2) k) (hg : g≠0) (hi : i<k) (hj : j<k) :
    g^i≠-1*g^j := by
  intro he
  have hh : i=j := hd.inj (pow_ne_zero _ hg) hi hj (by
    rw [←pow_mul,mul_comm,pow_mul,he,mul_pow,neg_sq,one_pow,one_mul,
      ←pow_mul (n:=j),mul_comm, pow_mul])
  rw [hh,neg_one_mul] at he
  apply pow_ne_zero j hg
  linear_combination (norm:=ring) (1/2 : ℂ)*he

theorem paired_unit (hg : ‖g‖=1) : UnitSet (twinSet g (-1) p q) := by
  intro x hx
  rcases mem_twinSet.mp hx with ⟨i,-,rfl⟩|⟨i,-,rfl⟩ <;> simp [norm_pow,hg]

theorem paired_size (hg : ‖g‖=1) (hd : Distinct (g^2) (p+q-1)) (hp : 0<p) (hq : 0<q) :
    (twinSet g (-1) p q).card=p+q := by
  have hz := unit_ne hg
  have ha := hd.weaken
  rw [twinSet,card_union_of_disjoint,card_image_of_injective _ (mul_right_injective₀ (neg_ne_zero.mpr one_ne_zero)),
    ha.card hz (by omega),ha.card hz (by omega)]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
  obtain ⟨j,hj,he⟩ := mem_tile.mp hy
  exact hd.sign hz (by omega) (by omega) he.symm

end Turn.Shapes

end Directions
