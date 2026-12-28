module

public import Directions.Rigidity.Trace27GridWalls

/-!
# A square's Euler difference as a combination of deficits
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff.Lattice

open scoped Classical
variable {n i j : ℕ} {t B R h M : ℝ} {u : ℕ → ℕ → ℝ}
variable {X Y : Mesh}


def deficit (B : ℝ) (f : Node → ℝ) : Mesh := fun i j => B - f (i,j)

def drift (u : Mesh) : Mesh := fun i j =>
  gridDiff (u i j) (u (i+1) j) (u i (j+1)) (u (i+1) (j+1))

theorem weight_box (B : ℝ) (p q : ℕ) (f : Node → ℝ) :
    weight p q f B = box p q (deficit B f) := by
  unfold weight rect
  rw [sum_product]
  rfl

theorem drift_split (B : ℝ) (u : Mesh) (i j : ℕ) :
    drift u i j =
      -pairX (pairY (deficit B (level u))) i j +
      2*pairY (deficit B (hor u)) i j + 2*pairX (deficit B (ver u)) i j -
      4*deficit B (quad u) i j := by
  simp only [drift,gridDiff,pairX,pairY,deficit,level,quad,hor,ver]
  ring

theorem drift_box (B : ℝ) (u : Mesh) (n : ℕ) :
    box n n (drift u) =
      -box n n (pairX (pairY (deficit B (level u)))) +
      2*box n n (pairY (deficit B (hor u))) + 2*box n n (pairX (deficit B (ver u))) -
      4*box n n (deficit B (quad u)) := by
  unfold box
  simp only [drift_split B,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← mul_sum]

theorem drift_walls (rise : rising n u)
    (hu : ∀ i j, i ≤ n → j ≤ n → u i j ≤ B) :
    box n n (drift u) ≤
      2*(wallY n (n+1) (deficit B (level u)) - wallY n n (deficit B (hor u))) +
      2*(wallX n (n+1) (deficit B (level u)) - wallX n n (deficit B (ver u))) := by
  have hh := weighted_euler rise hu
  simp only [weight_box] at hh
  have hc := corners n (deficit B (level u)) (fun i j hi hj => sub_nonneg.mpr (hu i j hi hj))
  rw [drift_box B,acrossY,acrossX n n (deficit B (ver u))]
  linarith only [hh,hc]

end Wolff.Lattice

end Directions
