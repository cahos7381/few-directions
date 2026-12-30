module

public import Lift30.Background.Groups.WeightUpper

/-!
# A sharp loss-sensitive quotient inequality for abelian groups
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}

theorem diag_le (A : Finset G) (z : G) : diag A z≤(torsion A).card := by
  rcases (A.filter fun x => x*x=z).eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp only [diag,h,card_empty,Nat.zero_le]
  obtain ⟨ha,rfl⟩ := mem_filter.mp hx
  rw [diag_at ha]
  exact card_filter_le ..

theorem quota (hA : A.Nonempty) (hk : (torsion A).card≤k) :
    A.card^2+2 ≤ (A/A).card+k+A.card+2*marked A+2*lost A*(lost A+k+1) := by
  have hv := weight hA (fun z => (diag_le A z).trans hk)
  rw [show 4*(1+k)*lost A=2*(2*(1+k)*lost A) by ring] at hv
  have hs := spread_total A
  rw [show 2*lost A*(lost A+k+1)=2*(lost A)^2+2*(1+k)*lost A by ring]
  omega

theorem bound (hA : A.Nonempty) (hk : (torsion A).card≤k) :
    A.card^2+2 ≤ (A/A).card+k+3*A.card+2*lost A*(lost A+k+1) := by
  have := quota hA hk
  have := marked_le A
  omega

theorem by_multiplicity (hA : A.Nonempty) (hk : (torsion A).card≤k)
    (hw : ∀ z, excess A z≤u) :
    A.card^2+2 ≤ (A/A).card+k+A.card+2*marked A+lost A*(u+2*k+2) := by
  have hv := weight hA (fun z => (diag_le A z).trans hk)
  rw [show 4*(1+k)*lost A=2*(2*(1+k)*lost A) by ring] at hv
  have hs := spread_le hw
  rw [show lost A*(u+2*k+2)=u*lost A+2*(1+k)*lost A by ring]
  rw [show u*(2*lost A)=2*(u*lost A) by ring] at hs
  omega

theorem general (hA : A.Nonempty) (hk : (torsion A).card≤k) (hn : 2≤A.card) :
    A.card^2+2 ≤ (A/A).card+k+3*A.card+lost A*(A.card+2*k) := by
  have hw (z) : excess A z≤A.card-2 := by
    exact Nat.sub_le_sub_right (card_filter_le ..) _
  have h := by_multiplicity hA hk hw
  rw [show A.card-2+2*k+2=A.card+2*k by omega] at h
  have := marked_le A
  omega

end Pressure

end Directions
