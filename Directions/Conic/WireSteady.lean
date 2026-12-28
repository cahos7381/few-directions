module

public import Directions.Conic.WireDepart

/-!
# Few windows with a reversal of the first or second differences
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

open Sweep Sweep.Equation Pencil
variable {H : Coeff} {Q : ℕ → ℂ} {F : ℕ → ℝ} {b₁ b₂ : Bool} {α β : ℝ} {f : Branch}

variable {G D : ℕ → ℝ}

theorem Rec.difference (h : Rec F α (n+1)) :
    Rec (dif F) α n := by
  intro i hi
  unfold dif
  linear_combination h (i+1) (by omega) - h i (by omega)

theorem steady_outside (hi : i<r) (hh : i∉cutsOff (dif (dif F)) r 191) :
    Steady (dif (win F i)) := by
  have hv := (not_not.mp fun h => hh (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)).2
  by_cases ht : 0<dif (dif F) i
  · left
    intro j l hj hl
    induction hj with
    | refl => exact le_rfl
    | @step l _ ih =>
      have h := sub_pos.mp ((hv l (by omega)).mp ht)
      apply (ih (by omega)).trans
      rw [win_dif,win_dif]
      exact h.le
  right
  intro j l hj hl
  induction hj with
  | refl => exact le_rfl
  | @step l _ ih =>
    have h := sub_nonpos.mp (le_of_not_gt fun e => ht ((hv l (by omega)).mpr e))
    apply le_trans _ (ih (by omega))
    rw [win_dif,win_dif]
    exact h

theorem steady_many (hf : Rec (dif F) α (r+192)) (hg : Rec (dif G) α (r+192))
    (hp : ∀ i≤r+192, 0<dif G i) :
    ((range r).filter fun i => ¬Steady (dif (win F i))).card ≤ 191 := by
  have he := hf.difference (n:=r+191)
  apply le_trans _ (he.scant (hg.restrict (by omega)) (fun i hi => hp _ (by omega))
    (by omega : r+191≤r+191+1))
  apply card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  exact by_contra fun ha => h (steady_outside (mem_range.mp hi) ha)

theorem straight_many (hf : Rec (dif F) α (r+192)) (hg : Rec (dif G) α (r+192))
    (hp : ∀ i≤r+192, 0<dif G i) (hn : ∀ i≤r+192, dif F i≠0) :
    ((range r).filter fun i => ¬Straight (win F i)).card ≤ 383 := by
  have hm := hf.scant hg hp (by omega : r+192≤r+192+1)
  have ht := steady_many hf hg hp
  apply le_trans _ (Nat.add_le_add hm ht)
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  by_contra hh
  rw [mem_union] at hh
  have hu := (not_not.mp fun he => hh (.inl (mem_filter.mpr ⟨hi,he⟩))).2
  refine h ⟨?_,by_contra fun he => hh (.inr (mem_filter.mpr ⟨hi,he⟩))⟩
  by_cases ha : 0<dif F i
  · exact .inl fun j hj => (win_dif F i j).symm ▸ (hu j hj).mp ha
  right
  intro j hj
  have hl := mem_range.mp hi
  rw [win_dif]
  exact lt_of_le_of_ne (le_of_not_gt fun he => ha ((hu j hj).mpr he)) (hn _ (by omega))

end Wiring

end Directions
