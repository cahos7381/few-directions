module

public import Lift30.Background.Rigidity.SharpCoverCyclic

/-!
# Ruling out equality in the cyclic bound beyond six vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Pressure.Cover CompleteViews.Rates

theorem jamison_full_strict (hp : 0<N) (hn : 7≤P.card)
    (hf : FitsOrder P N) (hm : (lines P).card=N) : 2*N+2*P.card≤P.card^2+1 := by
  by_cases hu : P.card≤7
  · have h := Turn.Mask.necessary hp hf
    rw [hm] at h
    unfold Turn.Mask.Table at h
    have he : P.card=7 := by omega
    rw [he,show Nat.choose 7 2=21 by decide] at h
    rw [he]
    omega
  obtain ⟨A,hA,hc,he⟩ := lifts hp hf (by omega) hm
  have h := strictly hA hp he (by omega)
  have hv := Pressure.Cover.budget A
  rw [he,cyc_card hp,hc] at hv
  omega

theorem jamison_restricted_strict {A : Finset ℕ} (hp : 0<N) (ha : A⊆range N)
    (hn : 7≤A.card) (hm : (Turn.Mask.labels N A).card=N) :
    2*N+2*A.card≤A.card^2+1 := by
  have hg := Complex.isPrimitiveRoot_exp N hp.ne'
  have hx := Turn.Isle.size hg ha
  rw [←hx] at hn ⊢
  exact jamison_full_strict hp hn (Critical.plain_fit (Turn.Isle.subset hp hg A))
    ((Turn.Mask.label_count hp hg ha).trans hm)


theorem jamison_full_equality (hp : 0<N) (hn : 6≤P.card)
    (hf : FitsOrder P N) (hm : (lines P).card=N) :
    2*N+2*P.card=P.card^2+2 ↔ P.card=6 ∧ N=13 := by
  constructor
  · intro he
    by_cases h : 7≤P.card
    · have := jamison_full_strict hp h hf hm
      omega
    have hx : P.card=6 := by omega
    rw [hx] at he
    exact ⟨hx,by omega⟩
  rintro ⟨hx,rfl⟩
  rw [hx]
  decide

end Directions
