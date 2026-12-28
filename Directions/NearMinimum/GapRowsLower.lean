module

public import Directions.NearMinimum.GapRowsPuncture

/-!
# Sharpness in all three final budgets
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

theorem three_lower (hn : 6≤n) (hD : 2≤D) (hd : D+1≤n) (hk : 1≤k) (hl : k≤3) :
    topRows n D k ∈ feasibleRows n (D*n-k) := by
  have hp : 0<n := by omega
  unfold topRows Board.extra
  split
  next he =>
    obtain ⟨rfl,rfl,h⟩ := he
    obtain ⟨P,I,T,cfg,hc,hi,hq⟩ := six (by omega : 7≤n+1) (by omega)
    exact ⟨P,I,T,by omega,cfg,by omega,by change (data P I T).card ≤ _; omega⟩
  obtain ⟨u,v,A,hc,ha,hb⟩ := small_class (by omega : 5≤n) hk hl
  obtain ⟨w,U,hU,hne,_,_,hw⟩ := pick_large (by omega : 3≤n) (by omega : D-1+2≤n) v
  obtain ⟨I,T,cfg,hi,hq⟩ := join hp (Subset.refl _) (Subset.refl _) hw hne ha
  rw [hU,card_roots hp,hc] at hi
  rw [hU] at hq
  have ht : (D-1)*n+n=D*n := by rw [←add_one_mul,Nat.sub_add_cancel (by omega)]
  exact ⟨_,I,T,card_roots hp,cfg,hi,by change (data (poly n) I T).card ≤ _; omega⟩

end Library

end CompleteViews

end Directions
