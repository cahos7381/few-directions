module

public import Lift30.Background.Rigidity.CloseDepthTrail

/-!
# Charging a distinct missing step to each point of the initial fibre
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin


def loadAt (S : Finset ℂ) (d : ℕ) (v : ℂ) := S.filter fun y => y^d=v

theorem mem_loadAt : x∈loadAt S d v ↔ x∈S ∧ x^d=v := mem_filter

theorem exit_before (hx : x∈S) (ho : x*g^k∉S) :
    ∃ j<k, x*g^j∈breaks S g := by
  induction k with
  | zero => simp [hx] at ho
  | succ k h =>
    by_cases hm : x*g^k∈S
    · exact ⟨k,by omega,mem_breaks.mpr ⟨hm,by rwa [pow_succ,←mul_assoc] at ho⟩⟩
    obtain ⟨j,hj,hb⟩ := h hm
    exact ⟨j,by omega,hb⟩

theorem step_project (hx : x^d=v) (j : ℕ) :
    (x*g^j)^d=v*(g^d)^j := by rw [mul_pow,hx,←pow_mul,mul_comm j,pow_mul]

theorem Trek.charge (a : Trek (shadow S d) v (g^d) k) (hg : g≠0) :
    (loadAt S d v).card ≤ ((breaks S g).filter fun y => y^d∈trail v (g^d) k).card := by
  have hb : ∀ x∈loadAt S d v, ∃ j<k, x*g^j∈breaks S g := by
    intro x hx
    obtain ⟨hm,he⟩ := mem_loadAt.mp hx
    exact exit_before hm (fun h => a.out (mem_image.mpr ⟨_,h,step_project he k⟩))
  choose! j hj ht using hb
  apply card_le_card_of_injOn (fun x => x*g^(j x))
  · intro x hx
    exact mem_filter.mpr ⟨ht x hx,mem_trail.mpr ⟨_,hj x hx,(step_project
      (mem_loadAt.mp hx).2 _).symm⟩⟩
  intro x hx y hy he
  have hs := congrArg (·^d) he
  change (x*g^(j x))^d=(y*g^(j y))^d at hs
  rw [step_project (mem_loadAt.mp hx).2,step_project (mem_loadAt.mp hy).2] at hs
  have he' : j x=j y := a.simple (hj x hx) (hj y hy) hs
  change x*g^(j x)=y*g^(j y) at he
  rw [he'] at he
  exact mul_right_cancel₀ (pow_ne_zero (j y) hg) he

theorem Trek.bound (a : Trek (shadow S d) v (g^d) k) (hg : g≠0) :
    (loadAt S d v).card ≤ (breaks S g).card :=
  (a.charge hg).trans (card_le_card (filter_subset ..))

end Turn.Rim

end Directions
