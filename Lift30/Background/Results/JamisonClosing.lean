module

public import Lift30.Background.Rigidity.PrismCount
public import Lift30.Background.Rigidity.PrismComplete

/-!
# The complete low-direction spectrum inside prescribed regular polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Rim

/-- No lower bound on the ambient order beyond positivity. -/
theorem jamison_runs_complete (hn : 5≤n) (ht : 2≤k) (hl : k≤n) (hm : m+4≤2*n)
    (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    (∃ S : Finset ℂ, S⊆roots N ∧ arc g k⊆S ∧ S.card=n ∧ (lines S).card=m) ↔
      LowSpectrum n m k N :=
  low_complete hn ht hl hm hp hg

theorem jamison_order_two (hn : 5≤n) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hr : m+4≤2*n ∨ N<2*n) :
    (∃ S : Finset ℂ, S.card=n ∧ (lines S).card=m ∧ ExactOrder S N) ↔
      Run.Has g N n m 2 :=
  order_two hn hp hg hr

theorem jamison_runs_border (hn : 5≤n) (hg : IsPrimitiveRoot g (2*n-2)) :
    Run.Has g (2*n-2) n (2*n-4) k ↔
      (Even n ∧ 2*k≤n) ∨
      (Odd n ∧ ∃ p, Nat.Prime p ∧ Odd p ∧ p∣n-1 ∧ k≤(n-1)/p+1) :=
  close_iff hn hg

theorem jamison_border_form (e : Border S N) :
    ∃ x∈S, ∃ r d δ, N=2*r*d ∧ 0<r ∧ 1<d ∧ Odd d ∧ IsPrimitiveRoot δ d ∧
      ∃! U, Slice U r ∧ make r d δ U=shift x⁻¹ S := by
  obtain ⟨x,hx,r,d,δ,he,f⟩ := e.obtain
  exact ⟨x,hx,r,d,δ,he,f.width,f.depth,f.odd,f.step,(classify f.depth f.odd f.step).mp f⟩

theorem jamison_border_count {d : ℕ} {δ : ℂ}
    (hr : 0<r) (hd : 1<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d) :
    ((((roots (2*r*d)).powerset).filter fun S =>
      Border S (2*r*d) ∧ absent S (2*r*d)={1,δ})).card=2^(r-1) :=
  count_family hr hd ho hg

end Directions
