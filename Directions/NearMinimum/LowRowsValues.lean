module

public import Directions.NearMinimum.LowRowsImpossible

/-!
# Sharp upper bounds at the three low budgets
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

theorem residue_two (hn : 10≤n) (hk : k+2≤n) (hd : n%3=1) (hr : r∈feasibleRows n k) :
    r≤4 ∧ (Odd n → r≤3) := by
  by_cases hl : r≤3
  · exact ⟨by omega,fun _ => hl⟩
  obtain ⟨X,A,V,W,h,hx,ha,hw⟩ := transfer_low hr (by omega) (s:=1)
    (by omega) (by decide) (by omega) (.inl (by omega))
  have he : W.card+2=X.card := by
    by_contra ht
    have := h.two_if_exact (by omega) (by omega) (by omega)
    omega
  have hs : SingleGap X A V W := ⟨h,by omega,by omega,he,by omega⟩
  have hf := hs.four
  refine ⟨by omega,fun ho => ?_⟩
  exact (FourStarts.impossible (show FourStarts X A V W from
    ⟨hs,by omega,hx.symm ▸ ho⟩)).elim

open Library

theorem no_values (hn : 0<n) (hk : k+3<n) : IsGreatest (feasibleRows n k) 0 :=
  ⟨empty_example hn k,fun _ hr => below hr hk⟩

theorem first_price (hn : 10≤n) (hk : k+3=n) :
    IsGreatest (feasibleRows n k) (if 3∣n then 6 else 2) := by
  split
  next hd => exact ⟨attain_six hn le_rfl hd hk.ge,fun _ h => six h (by omega) (by omega)⟩
  next hd => exact ⟨attain_two hn hk.ge,fun _ h => two h (by omega) hk.le hd⟩

theorem second_price (hn : 10≤n) (hk : k+2=n) :
    IsGreatest (feasibleRows n k) (if n%3=1 then (if Even n then 4 else 3) else 6) := by
  split
  next hd =>
    split
    next he =>
      exact ⟨attain_four (by omega) he hk.ge,fun _ h => (residue_two hn hk.le hd h).1⟩
    next he =>
      have ho : Odd n := by rw [Nat.even_iff] at he;rw [Nat.odd_iff];omega
      exact ⟨attain_three (by have := Nat.odd_iff.mp ho;omega : 12≤n) ho hk.ge,fun _ h => (residue_two hn hk.le hd h).2 ho⟩
  next hd =>
    refine ⟨?_,fun _ h => six h (by omega) (by omega)⟩
    by_cases hv : 3∣n
    · exact attain_six hn le_rfl hv (by omega)
    exact attain_six hn (by omega : n≤n+1) (by omega) (by omega)

theorem third_price (hn : 10≤n) (hk : k+1=n) : IsGreatest (feasibleRows n k) 6 := by
  refine ⟨?_,fun _ h => six h (by omega) (by omega)⟩
  rcases (show 3∣n ∨ 3∣n+1 ∨ 3∣n+2 by omega) with hd|hd|hd
  · exact attain_six hn le_rfl hd (by omega)
  · exact attain_six hn (by omega : n≤n+1) hd (by omega)
  exact attain_six hn (by omega : n≤n+2) hd (by omega)

end CompleteViews.Floor

end Directions
