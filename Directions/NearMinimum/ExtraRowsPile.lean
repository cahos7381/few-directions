module

public import Directions.NearMinimum.ExtraRowsMixed

/-!
# Pigeonholing many rows with a common first vertex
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

def SpreadRows (X : Finset ℂ) (T : ℕ → Tri) (J : Finset ℕ) :=
  ∀ i ∈ J, ∀ j ∈ J, i≠j → (base X (T i) ∩ base X (T j)).card ≤ 4

theorem many_first (hs : ∀ i ∈ J, (T i).a ∈ X) (hr : l*X.card < J.card) :
    ∃ M ⊆ J, M.card=l+1 ∧ ∀ i ∈ M, ∀ j ∈ M, (T i).a=(T j).a := by
  let f := fun i => (T i).a
  have ht : ∃ x ∈ X, l < Dilations.freq J f x := by
    by_contra! h
    have he := Dilations.freq_sum (D:=J) (C:=X) (g:=f) hs
    apply hr.not_ge
    rw [←he,mul_comm]
    exact sum_le_card_nsmul _ _ _ h
  obtain ⟨x,_,hx⟩ := ht
  have hc : l+1 ≤ (J.filter fun i => f i=x).card := by
    have he : Dilations.freq J f x = (J.filter fun i => f i=x).card := by
      unfold Dilations.freq;congr 1
    omega
  obtain ⟨M,hm,he⟩ := exists_subset_card_eq hc
  exact ⟨M,hm.trans (filter_subset ..),he,fun _ hi _ hj =>
    (mem_filter.mp (hm hi)).2.trans (mem_filter.mp (hm hj)).2.symm⟩

namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem pile (hs : J ⊆ contained I T X) (hr : l*X.card < J.card) :
    ∃ M ⊆ J, M.card=l+1 ∧ SpreadRows X T M := by
  have h (i) (hi : i ∈ J) : (T i).a ∈ X := (mem_filter.mp (hs hi)).2 (by simp [Tri.pts])
  obtain ⟨M,hm,he,hf⟩ := many_first h hr
  refine ⟨M,hm,he,?_⟩
  intro i hi j hj hn
  have hd := a₀.same_first (mem_filter.mp (hs (hm hi))).1 (mem_filter.mp (hs (hm hj))).1
    hn (hf _ hi _ hj)
  rw [disjoint_iff_inter_eq_empty.mp hd,card_empty]
  decide

theorem include_mixed (hs : M ⊆ I) (hp : SpreadRows X T M)
    (hi : i ∈ I) (he : ¬ (T i).pts ⊆ X) (hu : ∀ j ∈ M, sides (T i) ≠ sides (T j)) :
    SpreadRows X T (insert i M) := by
  intro j hj k hk h
  rcases mem_insert.mp hj with rfl|hj <;> rcases mem_insert.mp hk with h'|hk
  · exact (h h'.symm).elim
  · exact a₀.mixed hi (hs hk) he (hu _ hk)
  · subst k;rw [inter_comm]; exact a₀.mixed hi (hs hj) he (hu _ hj)
  exact hp _ hj _ hk h

end Stage

end CompleteViews

end Directions
