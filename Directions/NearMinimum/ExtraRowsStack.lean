module

public import Directions.NearMinimum.ExtraRowsCharge

/-!
# A lower bound on records from multiple rows and multiple columns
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

def stack (M : Finset ℕ) (T : ℕ → Tri) (X : Finset ℂ) :=
  M.biUnion fun i => base X (T i)

theorem meet_stack (h : ∀ i ∈ M, (R ∩ base X (T i)).card ≤ t) :
    (R ∩ stack M T X).card ≤ M.card*t := by
  have hs : R ∩ stack M T X ⊆ M.biUnion (fun i => R ∩ base X (T i)) := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hz'
    exact mem_biUnion.mpr ⟨_,hi,mem_inter.mpr ⟨hz,he⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ h)

theorem stack_lower (h : SpreadRows X T M) (hs : ∀ i ∈ M, X.card ≤ (base X (T i)).card+3) :
    M.card*X.card ≤ (stack M T X).card+3*M.card+4*M.card^2 := by
  induction M using Finset.induction_on with
  | empty => simp
  | @insert i M hi ih =>
    have ht := subset_insert i M
    have hi' := mem_insert_self i M
    have h₁ := ih (fun _ hj _ hk => h _ (ht hj) _ (ht hk)) (fun _ hj => hs _ (ht hj))
    have h₂ := meet_stack (M:=M) (R:=base X (T i)) (T:=T) (X:=X)
      (fun j hj => h _ hi' _ (ht hj) (fun he => hi (he.symm ▸ hj)))
    have h₃ := card_union_add_card_inter (base X (T i)) (stack M T X)
    rw [card_insert_of_notMem hi,show stack (insert i M) T X=base X (T i) ∪ stack M T X
      from biUnion_insert ..]
    linarith only [h₁,h₂,h₃,hs _ hi',Nat.zero_le M.card]

namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem combined (hn : 6 ≤ P.card) (hd : 0<D) (hh : 0<H)
    (hm : minimum Q D H ≤ P.card) (hs : M ⊆ I) (hm' : SpreadRows X T M)
    (ht : t ≤ (outside P X).card) :
    2*(M.card*X.card+t*(contained I T X).card) ≤ 2*(colors P I T).card +
      6*M.card+8*M.card^2+(4*t*M.card+t*t)*(P.card/H) := by
  obtain ⟨W,hw,hw',hc⟩ := representatives _ ht
  have hj : W ⊆ P \ X := hw.trans (erase_subset ..)
  let F := column (contained I T X) T
  let V := stack M T X
  have ha (p) (hp : p ∈ W) : (contained I T X).card ≤ (F p).card+M.card*(P.card/H) :=
    (a₀.column_size (hj hp)).symm.le.trans (Nat.le_add_right ..)
  have hb (p) (hp : p ∈ W) : (F p ∩ V).card ≤ M.card*(P.card/H) := by
    apply meet_stack
    intro i hi
    rw [Nat.le_div_iff_mul_le hh,mul_comm]
    exact a₀.any_row hn hd hm (hs hi) (hw hp)
  have hq' (p) (hp : p ∈ W) (q) (hq : q ∈ W) (hne : p ≠ q) :
      (F p ∩ F q).card ≤ P.card/H := by
    rw [Nat.le_div_iff_mul_le hh,mul_comm]
    exact (Nat.mul_le_mul_left _ (a₀.column_shared hn (hj hp) q)).trans
      ((a₀.separation hn hd hm).2 p (hw hp) q (hw hq) (fun h => hne (hw' hp hq h)))
  have hu := count_union V F ha hb hq'
  rw [hc] at hu
  have hv : V ∪ W.biUnion F ⊆ colors P I T := by
    apply union_subset
    · intro w hw
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp hw
      exact a₀.base_sub (hs hi) he
    intro w ha
    obtain ⟨p,hp,hu⟩ := mem_biUnion.mp ha
    exact column_sub (hj hp) hu
  have hl := stack_lower hm' (fun _ hi => a₀.base_lower (hs hi))
  change M.card*X.card ≤ V.card+3*M.card+4*M.card^2 at hl
  linarith only [hu,hl,card_le_card hv]

end Stage

end CompleteViews

end Directions
