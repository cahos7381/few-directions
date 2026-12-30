module

public import Lift30.Background.Rigidity.ShellIsotropicPartition

/-!
# A certificate by testing as many locations as there are centers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] {A B W : Finset G} {x y z a b c : G}
  {n k l p i j N r : ℕ}
variable {C : Set (Grid r)} {D : Set (Space r p)}
variable {K : Type*} [Zero K]

def witnesses (A W : Finset G) (q : G → K) (tag : G → G) :=
  ∀ w∈W, ∀ t∈A, (q (w-t)=0 ∧ tag (w-t)=w) ∨
    (w-t≠0 ∧ ∃ a∈A, ∃ b∈A, w-t=a-b)

theorem forced_form (h : partitionBy A B) (hc : W.card=B.card)
    {q : G → K} {tag : G → G} (ht : witnesses A W q tag)
    (hx : x∈B) (hy : y∈B) : q (x-y)=0 := by
  let Z := B.filter (fun z => q (z-y)=0)
  have hs : W⊆Z.image (fun z => tag (z-y)) := by
    intro w hw
    obtain ⟨t,ha,z,hz,he⟩ := h.onto (w+y)
    have hh : w-t=z-y := by rw [sub_eq_sub_iff_add_eq_add];exact he.symm.trans (add_comm _ _)
    have ht' := ht w hw t ha
    rw [hh] at ht'
    rcases ht' with ⟨hv,hu⟩|⟨hn,hb⟩
    · exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hv⟩,hu⟩
    exact (hn (h.diff hz hy hb)).elim
  have hk := (card_le_card hs).trans card_image_le
  rw [hc] at hk
  have hm : Z=B := eq_of_subset_of_card_le (filter_subset (fun z => q (z-y)=0) B) hk
  exact (mem_filter.mp ((show x∈Z from by rwa [hm]))).2

end Shell.Flow

end Directions
