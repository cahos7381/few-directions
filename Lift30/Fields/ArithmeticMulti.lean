/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticRichPack

/-!
# Classification of multiple angular classes with at most twice as many directions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



/-- Every multiple-phase circle set in the linear range is a packed progression,
apart from three complete cosets with all six products distinct. -/
theorem multi (hu : UnitSet P) (hc : 2≤Corona.classes P) (hn : 500≤P.card)
    (hm : (codes P).card≤2*P.card) :
    (∃ a w h k, Packed P a w h k) ∨ (∃ h, Triple P h) := by
  obtain ⟨A,M,B,α,β,o⟩ := rows_multi hu hc
  rcases rows_alternative o hn (by omega) with h|⟨h,e⟩
  · exact .inl h
  rcases M.eq_empty_or_nonempty with ht|ht
  · by_cases he : InOrbit A h ∧ InOrbit B h
    · obtain ⟨a,w,hp⟩ := e.pack_two ht he.1 he.2
      exact .inl ⟨_,_,_,_,hp⟩
    exact .inr ⟨_,e.triple_two ht hn hm (not_and_or.mp he)⟩
  have hM := e.middle ht hn hm
  by_cases hl : ∃ a∈A, ∃ x∈M, ∃ b∈B, (x*x)^h=(a*b)^h
  · obtain ⟨a,ha,x,hx,b,hb,he⟩ := hl
    exact .inl ⟨_,_,_,_,hM.pack ha hx hb he⟩
  exact .inr ⟨h,hM.triple hl⟩

theorem multi_positive (hu : UnitSet P) (hc : 2≤Corona.classes P) (hn : 500≤P.card)
    (hm : (codes P).card<2*P.card) :
    ∃ a w h k, Packed P a w h k := by
  rcases multi hu hc hn hm.le with h|⟨h,ht⟩
  · exact h
  exact (hm.ne ht.count).elim

theorem multi_elliptic (hu : UnitSet P) (hp : Over K P)
    (hc : 2≤Corona.classes P) (hn : 500≤P.card) (hm : (codes P).card≤2*P.card) :
    (∃ a w h k, Packed P a w h k ∧ Compatible K h w ∧
      (stack a w h (k+1) \ P).card+2*P.card≤(codes P).card+h+2) ∨
      (∃ h, Triple P h) := by
  rcases multi hu hc hn hm with ⟨a,w,h,k,o⟩|e
  · exact .inl ⟨a,w,h,k,o,o.compatible hp (by omega),o.omissions⟩
  exact .inr e

end Directions.BandGap.Lift.Drop.Gram.Window
