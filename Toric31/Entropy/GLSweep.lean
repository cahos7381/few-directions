/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLDeficit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label.General

open Fibres Real
open scoped Pointwise Topology
variable {d r C L k e m M H N : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X ℓ : ℝ}

variable (h : Twisted B q v A C L e)
variable {level : ℝ}

def gTag (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) (U : Finset (Grid d))
    (m : ℕ) (level : ℝ) (n : Grid d) (x : ℂ) : Finset (Grid d) :=
  U.filter fun z => level ≤ score q v A (n-corner m z) x

theorem gTagSub (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) (U : Finset (Grid d))
    (m : ℕ) (level : ℝ) (n : Grid d) (x : ℂ) : gTag q v A U m level n x ⊆ U :=
  filter_subset _ _

def Twisted.good (U : Finset (Grid d)) (m : ℕ) (level : ℝ) (n : Grid d) (x : ℂ) :=
  ∀ i : B, gTag q v A U m level n x =
    gTag q v h.target U m level (n+i.val) (h.move i x)

def Twisted.inputs (U : Finset (Grid d)) (m : ℕ) (level : ℝ) (n : Grid d) :=
  A.filter (h.good U m level n)

abbrev Probe (B : Finset (Grid d)) := ((Grid d × ℂ) × (B × Grid d))

def pre (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) (m : ℕ) (w : Probe B) : ℝ :=
  score q v A (w.1.1-outer m w.2.2) w.1.2

def Twisted.post (m : ℕ) (w : Probe B) : ℝ :=
  score q v h.target (w.1.1+w.2.1.val-outer m w.2.2) (h.move w.2.1 w.1.2)

def checks (B : Finset (Grid d)) (U : Finset (Grid d)) (A : Finset ℂ) (M : ℕ) : Finset (Probe B) :=
  (U ×ˢ A) ×ˢ (univ ×ˢ box d M)

theorem Twisted.sweep_gain (hr : 0 < r) (U : Finset (Grid d)) (m M : ℕ) :
    (∀ w∈checks B U A M, pre q v A m w ≤ h.post m w) ∧
    (∑ w∈checks B U A M, (h.post m w - pre q v A m w)) ≤
      U.card*(B.card:ℝ)*M^d*((r:ℝ)*e) := by
  constructor
  · intro w hw
    exact (h.cost hr _ _ _).1 _ (mem_product.mp (mem_product.mp hw).1).2
  rw [checks,sum_product_right]
  refine le_trans (b:=∑ _p∈(univ (α:=B) ×ˢ box d M),
    ∑ _n∈U, (r:ℝ)*e) ?_ ?_
  · apply sum_le_sum
    intro p _
    rw [sum_product]
    exact sum_le_sum fun n _ => (h.cost hr p.1 n (outer m p.2)).2
  simp only [sum_const,nsmul_eq_mul,card_product,card_univ,Fintype.card_coe,
    box_card,Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by ring)

end Label.General

end ComplexGap


end Directions.Critical
