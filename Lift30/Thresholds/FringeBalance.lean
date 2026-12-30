/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterMinimum

/-!
# Interior deletions in the stack test
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


/-- The number of omitted points on interior layers. -/
def inside (P : Finset ℂ) (a g : ℂ) (h k : ℕ) :=
  Corona.loss P a g h (k+2)+(tip P (a*g^(k+1)) h).card-h

namespace Fringe
variable (o : Fringe P a g h k)
include o

theorem first : (tip P a h).Nonempty :=
  o.elim (fun c => card_pos.mp c.tip_pos) (fun c => c.first)

theorem last : (tip P (a*g^(k+1)) h).Nonempty :=
  o.elim (fun c => c.occupied (by omega)) (fun c => c.last)

theorem outside : inside P a g h k+h=
    Corona.loss P a g h (k+2)+(tip P (a*g^(k+1)) h).card := by
  have hi : h≤Corona.loss P a g h (k+2)+(tip P (a*g^(k+1)) h).card := by
    rcases o with c|c
    · rw [add_comm];exact c.others (by omega) (by omega)
    have he := c.frame.loss_eq c.sub
    rw [show k+2-1=k+1 by omega,add_mul,one_mul] at he
    have := c.population
    omega
  exact Nat.sub_add_cancel hi

theorem population : P.card+inside P a g h k =
    k*h+(tip P a h).card+(tip P (a*g^(k+1)) h).card := by
  have he := o.frame.loss_eq o.sub
  rw [show k+2-1=k+1 by omega,add_mul,one_mul] at he
  have := o.outside
  omega

theorem balance : (codes P).card+s=2*P.card ↔
    h+(products (tip P a h)).card+(products (tip P (a*g^(k+1)) h)).card+
      2*inside P a g h k+s=2*(tip P a h).card+2*(tip P (a*g^(k+1)) h).card := by
  rw [o.test,Test]
  have := o.outside
  omega

theorem length (hn : 5≤Corona.classes P) : 2≤k := by
  rcases o with c|c
  · rw [c.width] at hn;omega
  exact c.length

theorem border (hk : 2≤k) (he : inside P a g h k=0) : Border P a g h k := by
  have hs : Directions.layer h (a*g^(k+1)) \ P ⊆
      (stack a g h (k+2) \ Directions.layer h a) \ P := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨Corona.Frame.layer_sub (by omega) hz,
      disjoint_left.mp (o.frame.first_disjoint (by omega : 0<k+1)) hz⟩,hz'⟩
  have hi := card_inter_add_card_sdiff (Directions.layer h (a*g^(k+1))) P
  rw [card_layer o.frame.pos (unit_ne (o.frame.coord_unit _)),inter_comm] at hi
  have hj := o.outside
  unfold tip Corona.loss at hj
  have hh := eq_of_subset_of_card_le hs (by omega)
  refine ⟨o.frame,hk,o.sub,o.first,o.last,?_⟩
  intro i hai hbi z hz
  by_contra hn
  have hs : z∈Directions.layer h (a*g^(k+1)) \ P := by
    rw [hh]
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨Corona.Frame.layer_sub (by omega) hz,
      disjoint_left.mp (o.frame.first_disjoint hai) hz⟩,hn⟩
  exact disjoint_left.mp (o.frame.disjoint hbi.ne) hz (mem_sdiff.mp hs).1

theorem centre_labels : middle a g h (k+2)⊆products P :=
  o.elim Gram.mid_sub (fun c => c.mid_sub)
end Fringe

end Directions.BandGap.Lift.Drop.Gram.Three
