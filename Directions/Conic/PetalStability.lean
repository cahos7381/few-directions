module

public import Directions.Conic.PetalScene

/-!
# A quantitative stability statement with an exact deletion count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


/-- The step need not have finite order. -/
def Form (P : Finset ℂ) (h k : ℕ) := ∃ (L : PlaneMap) (g : ℂ),
  ‖g‖=1 ∧ Distinct (g^h) (2*k) ∧ P.image L⊆layers g h k

theorem large_order (hh : 0<h) (hk : 2≤k) (hm : (lines P).card=(2*k-1)*h)
    (hf : ¬FitsOrder P (lines P).card) (hs : P.image L⊆layers g h k) :
    Distinct (g^h) (2*k) := by
  intro j hj hje he
  have hp := Nat.mul_pos hj hh
  have ht : FitsOrder P (j*h) :=
    ⟨L,hs.trans (layers_sub hh hp (dvd_mul_left _ _) (by rw [mul_comm,pow_mul,he]))⟩
  have hl := ht.count hp
  have hu := Nat.mul_le_mul_right h (show j≤2*k-1 by omega)
  exact hf ((le_antisymm hl (hu.trans_eq hm.symm)) ▸ ht)

namespace Scene
variable (c : Scene P F A H X s t i)
include c

theorem shape (hl : vacancies P i+(X.card-A.card)<2*H.card) :
    Form P H.card (phases H.card A).card := by
  obtain ⟨x,-,k,hk,hx,hw,hm⟩ := c.run c.sweep c.proper (c.first_bound.trans_lt hl)
  have he := Nat.eq_of_mul_eq_mul_right c.positive (c.size.symm.trans hw)
  rw [he]
  let L := multiplyBy (x : ℂ)⁻¹ (inv_ne_zero x.ne_zero)
  have hs : P.image (F.trans L)⊆layers (↑(t/s)) H.card k := by
    have hi := image_mono L (coords_mono c.contain)
    rw [←c.eq,hx,normalize_block c.group,image_image] at hi
    exact hi
  exact ⟨_,_,c.step,large_order c.positive hk (c.sizeB.trans hm) c.fails hs,hs⟩

end Scene

theorem Frame.uniform (f : Frame P F A H X) (hp : Regular P) :
    ∀ i, i+1<(lines P).card →
      P.card≤(phases H.card A).card * vacancies P i ∧
      2*P.card+(X.card-A.card)≤(lines P).card+vacancies P i ∧
      (vacancies P i+(X.card-A.card)<2*H.card → Form P H.card (phases H.card A).card) := by
  intro i hi
  obtain ⟨s,t,c⟩ := f.scene hp hi
  exact ⟨c.length,c.excess_le,c.shape⟩

end Turn.Petals

end Directions
