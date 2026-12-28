module

public import Directions.Conic.FormSlot

/-!
# Starting the alternating path at the complex unit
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


structure Rail (P : Finset ℂ) (i : ℕ) (M : ℕ → ℂ) (F : PlaneMap) : Prop extends Row P i M where
  big : 5≤P.card
  unit : ∀ x∈P, ‖F x‖=1
  start : F (M 0)=1

theorem rail (hP : Regular P) (he : OnEllipse P) (hn : 5≤P.card) (hv : vacancies P i=2) :
    ∃ M F, Rail P i M F := by
  obtain ⟨M,o⟩ := number hP hv
  obtain ⟨L,hu⟩ := he
  have hx := hu _ (o.mem 0 (by omega))
  have ht : ‖conj (L (M 0))‖=1 := by rw [norm_conj,hx]
  refine ⟨M,L.trans (multiplyBy _ (unit_ne ht)),o,hn,?_,?_⟩
  · intro x hx
    change ‖conj (L (M 0))*L x‖=1
    rw [norm_mul,ht,hu _ hx,one_mul]
  exact (mul_comm ..).trans (unit_conj hx)

namespace Rail
variable (o : Rail P i M F)
include o

theorem nz (hj : j<P.card) : F (M j)≠0 := unit_ne (o.unit _ (o.mem _ hj))

theorem image_unit : UnitSet (P.image F) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact o.unit _ hx

theorem product (ha : At P i a) (hb : At P (i+1) b) (hj : j+1<P.card) :
    F (M j)*F (M (j+1))=(label F a : ℂ) ∨ F (M j)*F (M (j+1))=(label F b : ℂ) := by
  rcases (chain_iff o.reg).mp (o.link hj) with h|h
  · left;rw [←ha.eq h,product_label o.reg h.fst h.snd h.ne (o.unit _ h.fst) (o.unit _ h.snd)]
  right;rw [←hb.eq h,product_label o.reg h.fst h.snd h.ne (o.unit _ h.fst) (o.unit _ h.snd)]

end Rail

end Turn.Shapes

end Directions
