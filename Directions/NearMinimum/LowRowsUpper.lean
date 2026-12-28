module

public import Directions.NearMinimum.LowRowsExact

/-!
# Upper bounds on the lowest four budgets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

theorem below (hr : r∈feasibleRows n k) (hk : k+3<n) : r≤0 := by
  obtain ⟨P,J,T,hp,cfg,hj,hc⟩ := hr
  by_contra! ht
  obtain ⟨i,hi⟩ := card_pos.mp (hj.symm ▸ ht : 0<J.card)
  change (data P J T).card ≤ k at hc
  rw [size] at hc
  have hs := (card_le_card (pair_sub (P:=P) (T:=T) i hi)).trans hc
  have he := cfg.base_card hi
  omega

theorem transfer_low (hr : r∈feasibleRows n k) (hn : 9≤n)
    (hb : k+3≤n+s) (hs : s≤2) (ha : 3≤r)
    (hx : r>s+2 ∨ (s+2≤r ∧ (Odd r ∨ Odd n))) :
    ∃ X A V W, Charted X A V W ∧ X.card=n ∧ A.card=r ∧ W.card≤k := by
  obtain ⟨P,J,T,hp,cfg,hj,hc⟩ := hr
  change (data P J T).card ≤ k at hc
  have hc' := hc
  rw [size] at hc'
  have hu : Narrow P J T s := ⟨cfg,by omega,by omega⟩
  have ho := hu.tight (by omega) (by rwa [hj,hp])
  obtain ⟨X,A,V,W,h,h₁,h₂,h₃⟩ := extract cfg ho (by omega) (card_pos.mp (by omega)) (by omega)
  exact ⟨X,A,V,W,h,h₁.trans hp,h₂.trans hj,h₃.trans_le hc⟩

theorem six (hr : r∈feasibleRows n k) (hn : 9≤n) (hk : k<n) : r≤6 := by
  by_contra! ht
  obtain ⟨X,A,V,W,h,hx,ha,hw⟩ := transfer_low hr hn (s:=2)
    (by omega) (by decide) (by omega) (.inl (by omega))
  have := h.at_most_six (by omega)
  omega

theorem two (hr : r∈feasibleRows n k) (hn : 9≤n) (hk : k+3≤n) (hd : ¬3∣n) : r≤2 := by
  by_contra! ht
  obtain ⟨X,A,V,W,h,hx,ha,hw⟩ := transfer_low hr hn hk (s:=0)
    (by decide) (by omega) (.inl (by omega))
  have := h.two_if_exact (by omega) (by omega) (by omega)
  omega

end CompleteViews.Floor

end Directions
