/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelThreshold
public import Facets31.Labels.LabelGrid

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {C M k : ℕ}
variable (h : Frame q v A C e)

variable {U : Finset (Grid d)} {α β ρ level : ℝ}

def tag (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) (U : Finset (Grid d))
    (m : ℕ) (level : ℝ) (n : Grid d) (x : ℂ) : Finset (Grid d) :=
  U.filter fun z => level ≤ info q v A (n-corner m z) x

theorem tag_sub (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) (U : Finset (Grid d))
    (m : ℕ) (level : ℝ) (n : Grid d) (x : ℂ) : tag q v A U m level n x ⊆ U :=
  filter_subset _ _

def Frame.good (U : Finset (Grid d)) (m : ℕ) (level : ℝ) (n : Grid d) (x : ℂ) :=
  ∀ i : Option (Fin d), tag q v A U m level n x =
    tag q v h.target U m level (n+shift i) (h.move i x)

def Frame.inputs (U : Finset (Grid d)) (m : ℕ) (level : ℝ) (n : Grid d) :=
  A.filter (h.good U m level n)

abbrev Test (d : ℕ) := ((Grid d × ℂ) × (Option (Fin d) × Grid d))

def before (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) (m : ℕ) (w : Test d) : ℝ :=
  info q v A (w.1.1-outer m w.2.2) w.1.2

def Frame.after (m : ℕ) (w : Test d) : ℝ :=
  info q v h.target (w.1.1+shift w.2.1-outer m w.2.2) (h.move w.2.1 w.1.2)

def tests (U : Finset (Grid d)) (A : Finset ℂ) (M : ℕ) : Finset (Test d) :=
  (U ×ˢ A) ×ˢ (univ ×ˢ box d M)

theorem Frame.sweep_gain (U : Finset (Grid d)) (m M : ℕ) :
    (∀ w∈tests U A M, before q v A m w ≤ h.after m w) ∧
    (∑ w∈tests U A M, (h.after m w - before q v A m w)) ≤
      U.card*((d:ℝ)+1)*M^d*((r:ℝ)*e) := by
  constructor
  · intro w hw
    exact (h.cost _ _ _).1 _ (mem_product.mp (mem_product.mp hw).1).2
  rw [tests,sum_product_right]
  refine le_trans (b:=∑ _p∈(univ (α:=Option (Fin d)) ×ˢ box d M),
    ∑ _n∈U, (r:ℝ)*e) ?_ ?_
  · apply sum_le_sum
    intro p _
    rw [sum_product]
    exact sum_le_sum fun n _ => (h.cost p.1 n (outer m p.2)).2
  simp only [sum_const,nsmul_eq_mul,card_product,card_univ,Fintype.card_option,
    Fintype.card_fin,box_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  exact le_of_eq (by ring)


end Label

end ComplexGap

end Directions.Critical
