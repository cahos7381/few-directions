module

public import Directions.NearMinimum.ExtraRowsPile

/-!
# One more large row than the integer part of the density
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}
namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem choose_rows (hn : 6 ≤ P.card) (he : Progressions.limit (2^30*D^5) < P.card)
    (hx : X.card < P.card) (hl : 2*((P \ X).card*(6*D)) ≤ P.card)
    (hr : l*P.card ≤ I.card) (hi : 0<I.card) :
    ∃ M ⊆ I, M.card=l+1 ∧ SpreadRows X T M := by
  rcases Nat.eq_zero_or_pos l with h|h
  · obtain ⟨i,hi⟩ := card_pos.mp hi
    exact ⟨{i},singleton_subset_iff.mpr hi,by simp [h],by simp [SpreadRows]⟩
  by_cases hsub : I ⊆ contained I T X
  · exact a₀.pile hsub ((Nat.mul_lt_mul_of_pos_left hx h).trans_le hr)
  obtain ⟨i,hi,ho⟩ := not_subset.mp hsub
  have hne : ¬(T i).pts ⊆ X := fun hh => ho (mem_filter.mpr ⟨hi,hh⟩)
  let J := contained I T X \ group I T (sides (T i))
  have hj : J ⊆ contained I T X := sdiff_subset
  have hh := a₀.cfg.parallel hn a₀.colors_le he (sides (T i))
  have ht := card_sdiff_add_card_inter (contained I T X) (group I T (sides (T i)))
  have hc := card_le_card (show contained I T X ∩ group I T (sides (T i)) ⊆
    group I T (sides (T i)) from inter_subset_right)
  have hu : (l-1)*X.card < J.card := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hx.le)
    have hl' : (l-1)*P.card+P.card=l*P.card := by
      rw [←add_one_mul,show l-1+1=l by omega]
    have h₁ := a₀.cfg.loss hn a₀.colors_le X
    unfold J
    omega
  obtain ⟨M,hm,hs,hp⟩ := a₀.pile hj hu
  have ht' : M ⊆ I := (hm.trans hj).trans (filter_subset ..)
  have hi' : i ∉ M := fun h => ho (hj (hm h))
  refine ⟨insert i M,insert_subset hi ht',by rw [card_insert_of_notMem hi',hs];omega,
    a₀.include_mixed ht' hp hi hne ?_⟩
  intro j hj h
  exact (mem_sdiff.mp (hm hj)).2 (mem_filter.mpr ⟨ht' hj,h.symm⟩)

end Stage

end CompleteViews

end Directions
