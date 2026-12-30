module

public import Lift30.Background.Groups.CyclicAuditLow

/-!
# All least orders and the isolated hole with five to seven vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Mask

/-- No regularity assumption on the points and no exceptions for small positive N. -/
theorem jamison_small_orders (hn : 5≤n) (hu : n≤7) :
    (∃ P : Finset ℂ, P.card=n ∧ (lines P).card=m ∧ ExactOrder P N) ↔
      Mask.Spectrum n m N :=
  all_orders hn hu

/-- An adjacent triple is always attainable at the same least order. -/
theorem jamison_small_triple (hn : 5≤n) (hu : n≤7) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    Run.Order n m N ↔ Run.Has g N n m 3 :=
  ⟨fun h => all_build hn hu hp hg (all_only hn hu h),has_exact hn hp hg⟩

theorem jamison_small_hosts (hn : 5≤n) (hu : n≤7) (hp : 0<N) (hl : 2*n≤m+3) :
    (∃ P : Finset ℂ, P.card=n ∧ (lines P).card=m ∧ FitsOrder P N) ↔
      Mask.Table n m N := by
  constructor
  · rintro ⟨P,rfl,rfl,h⟩
    exact Mask.necessary hp h
  intro h
  obtain ⟨P,hc,he,hx⟩ := (precise hn hu hp hl).mpr h
  exact ⟨P,hc,he,hx.fits⟩

theorem jamison_small_gap {M : ℕ} (hn : 5≤n) (hu : n≤7) (hl : 2*n≤m+3) (h : N<M) :
    Run.Order n m N ∧ ¬Run.Order n m M ↔ n=7 ∧ m=20 ∧ N=24 ∧ M=25 :=
  hole hn hu hl h

theorem jamison_seven_twenty :
    (∃ P : Finset ℂ, P.card=7 ∧ (lines P).card=20 ∧ ExactOrder P N) ↔
      N=24 ∨ 26≤N := by
  rw [jamison_small_orders (by decide) (by decide)]
  unfold Mask.Spectrum Mask.Table
  rw [show Nat.choose 7 2=21 by decide]
  omega

end Directions
