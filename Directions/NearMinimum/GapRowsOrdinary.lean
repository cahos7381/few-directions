module

public import Directions.NearMinimum.GapRowsThree

/-!
# The small class on a complete polygon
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

variable {G : Type*} [CommGroup G] {α β γ δ : G}

namespace Library
open RimRows ManyRim
variable {L₀ L₁ : Finset Tri} {h : ℕ}

open Board

theorem small_class (hn : 5≤n) (hk : 1≤k) (hl : k≤3) :
    ∃ (u v : ℂ) (A : Finset ℂ), A.card=ordinary n k ∧
      (∀ a ∈ A, (shapeRow u v a).Proper (poly n)) ∧
      (charted (poly n) (orbit u v A)).card+k ≤ n := by
  unfold ordinary slots
  split
  next hd =>
    have hp : 0<n := by omega
    have hw : 0<ways n * 3 := by unfold ways;split <;> decide
    have hw' : ways n * 3 ∣ n := by
      unfold ways
      split
      next h => rw [Nat.even_iff] at h;omega
      simpa using hd
    have hs : ways n * 3 ∣ 6 := by unfold ways;split <;> decide
    obtain ⟨u,v,ht,hc,_⟩ := thirds hp hd (divides hw hp hw') (divides hw (by decide) hs)
    exact ⟨u,v,_,card_roots hw,ht,le_trans (Nat.add_le_add_left hl _) hc⟩
  exact small_stencil hn hk hl

theorem pick_large (hn : 3≤n) (hd : D+2≤n) (v : ℂ) :
    ∃ (w : ℂ) (U : Finset ℂ), U.card=D ∧ w≠v ∧ w ∈ poly n ∧
      U ⊆ poly n ∧ (∀ u ∈ U, ∀ x ∈ poly n, (shapeRow u w x).Proper (poly n)) := by
  have hp : 0<n := by omega
  have hc := card_erase_add_one (one_mem_roots hp)
  rw [card_roots hp] at hc
  obtain ⟨w,hw,hne⟩ := exists_mem_ne (show 1<((poly n).erase 1).card by unfold poly;omega) v
  obtain ⟨hw₁,hw₂⟩ := mem_erase.mp hw
  have hc' := card_erase_add_one hw
  obtain ⟨U,hu,hl⟩ := exists_subset_card_eq (show D ≤ (((poly n).erase 1).erase w).card
    by unfold poly at *; omega)
  refine ⟨w,U,hl,hne,hw₂,hu.trans ((erase_subset ..).trans (erase_subset ..)),?_⟩
  intro u h x hx
  obtain ⟨h₁,h₂⟩ := mem_erase.mp (hu h)
  obtain ⟨h₃,h₄⟩ := mem_erase.mp h₂
  exact legal hp h₄ hw₂ hx h₃ hw₁ h₁

end Library

end CompleteViews

end Directions
