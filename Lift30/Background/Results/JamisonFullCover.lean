module

public import Lift30.Background.Groups.BoundedCoverCyclic

/-!
# A lower bound on the vertices needed to cover every polygon direction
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

theorem jamison_full_directions (hp : 0<N) (hn : 6≤P.card)
    (hf : FitsOrder P N) (hm : (lines P).card=N) : 2*N+2*P.card≤P.card^2+2 := by
  by_cases hu : P.card≤7
  · have h := Turn.Mask.necessary hp hf
    rw [hm] at h
    unfold Turn.Mask.Table at h
    rcases show P.card=6 ∨ P.card=7 by omega with he|he
    · rw [he,show Nat.choose 6 2=15 by decide] at h
      rw [he]
      omega
    rw [he,show Nat.choose 7 2=21 by decide] at h
    rw [he]
    omega
  obtain ⟨A,hA,hc,he⟩ := lifts hp hf hn hm
  have h := last hA hp he (by omega)
  have hv := Pressure.Cover.budget A
  rw [he,cyc_card hp,hc] at hv
  omega

theorem jamison_restricted_basis {A : Finset ℕ} (hp : 0<N) (ha : A⊆range N)
    (hn : 6≤A.card) (hm : (Turn.Mask.labels N A).card=N) :
    2*N+2*A.card≤A.card^2+2 := by
  have hg := Complex.isPrimitiveRoot_exp N hp.ne'
  have hx := Turn.Isle.size hg ha
  rw [←hx] at hn ⊢
  exact jamison_full_directions hp hn (Critical.plain_fit (Turn.Isle.subset hp hg A))
    ((Turn.Mask.label_count hp hg ha).trans hm)

theorem jamison_full_sharp :
    (∃ P : Finset ℂ, P.card=6 ∧ (lines P).card=13 ∧ ExactOrder P 13) ∧
    (∃ Q : Finset ℂ, Q.card=5 ∧ (lines Q).card=9 ∧ ExactOrder Q 9) := by
  constructor <;> rw [jamison_small_orders (by decide) (by decide)] <;>
    unfold Turn.Mask.Spectrum Turn.Mask.Table <;>
    norm_num [show Nat.choose 6 2=15 by decide,show Nat.choose 5 2=10 by decide]

end Directions
