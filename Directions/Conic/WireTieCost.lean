module

public import Directions.Conic.WireMotion

/-!
# Number of paths at the height of an endpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {T : ℕ} {U : Finset (Path P r)} {a₀ a₁ : Path P r}
variable {v₀ v₁ : Slot P r} {D Z : Finset (Slot P r)} {L : ℕ}

namespace Board
variable (G : Board P)

def ties (U : Finset (Path P r)) (v : Slot P r) := (G.frame U).depth (G.source v)

theorem ties_eq (hP : Regular P) (U : Finset (Path P r)) (v : Slot P r) (hi : v.2<r) :
    G.ties U v = ∑ b∈U, if Equation.IsHit b.f (link v).1 then 1 else 0 := by
  have hx : (link v).1∈P := v.1.full.sub ((v.1.distinct hP).mem (v.2+7) (by omega))
  unfold ties Frame.depth
  apply sum_congr rfl
  intro b _
  simp only [frame,source,G.right _ hx,Equation.IsHit]
  congr 1

theorem point_ties (hP : Regular P) (a b : Path P r) :
    (∑ i∈range r, if Equation.IsHit b.f (link (a,i)).1 then 1 else 0) ≤
      4+(if a.X=b.X then r else 0) := by
  rw [←card_filter]
  split
  next => exact (card_filter_le ..).trans (by rw [card_range];omega)
  next hn =>
    have hc : (a.X∩b.X).card≤4 := by
      by_contra! he
      exact hn (a.full.same hP.gen b.full (by omega))
    apply le_trans _ hc
    apply card_le_card_of_injOn (fun i => a.Q (i+7))
    · intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      have hm := (a.distinct hP).mem (i+7) (by have := mem_range.mp hi;omega)
      exact mem_inter.mpr ⟨hm,b.follow.back _ (a.full.sub hm) he⟩
    intro i hi j hj he
    have hi := mem_range.mp (mem_filter.mp hi).1
    have hj := mem_range.mp (mem_filter.mp hj).1
    exact Nat.add_right_cancel ((a.distinct hP).sep (i+7) (by omega) (j+7) (by omega) he)

theorem ties_le (hP : Regular P) (H : Pack U T) :
    (∑ v∈sites U,G.ties U v) ≤ U.card*(4*U.card+T^2*r) := by
  rw [sites,sum_product,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro a ha
  rw [sum_congr rfl (fun i hi => G.ties_eq hP U (a,i) (mem_range.mp hi)),sum_comm]
  apply (sum_le_sum fun b _ => point_ties hP a b).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm,←sum_filter,sum_const,smul_eq_mul]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (H.copies hP ha))

end Board

end Wiring

end Directions
