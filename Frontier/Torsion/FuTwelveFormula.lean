/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveTyped

/-!
# Interfaces for exact projective substitutions
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

variable {m : ℕ} {U : Finset ℂ} {e f A b c C K E u v w z i j : ℂ}
  {F : Form} {σ : ℂ ≃+* ℂ}

theorem Test.rescaled {p q r s x y X Y : ℂ} (ht : Test σ A b c C K)
    (h₁ : x*(C^2-4*c*K)=p) (h₂ : y*(A^2-4*b)=q)
    (h₃ : X*(A*c-C)=r) (h₄ : Y*(b*C-K*A)=s)
    (hz : x*σ X=y*σ Y) : p*σ r=q*σ s := by
  unfold Test at ht
  rw [←h₁,←h₂,←h₃,←h₄,map_mul,map_mul,mul_mul_mul_comm x,mul_mul_mul_comm y,hz,ht]

theorem quad_mem : i∈quad u v w z ↔ i=u ∨ i=v ∨ i=w ∨ i=z := by simp [quad]

theorem duo_sum (h : duo e f=duo i j) : e+f=i+j := by
  simpa [duo] using congrArg Multiset.sum h

theorem duo_prod (h : duo e f=duo i j) : e*f=i*j := by
  simpa [duo] using congrArg Multiset.prod h

theorem quad_sum (h : U.val=quad u v w z) : (∑ i∈U,i)=u+v+w+z := by
  simpa [quad,sum_val,add_assoc] using congrArg Multiset.sum h

namespace Column
variable (d : Column m F U e f)
include d

theorem noncube (h : U.val=quad u v w z)
    (hu : u^3=1) (hv : v^3=1) (hw : w^3=1) (hz : z^3=1) : False := by
  have hs : U⊆_root_.Directions.roots 3 := by
    intro i hi
    change i∈U.val at hi
    rw [h,quad_mem] at hi
    rw [mem_roots (by decide)]
    rcases hi with rfl|rfl|rfl|rfl <;> assumption
  have hn := card_le_card hs
  rw [d.card,card_roots (by decide)] at hn
  omega

theorem formula (hs : Shift m σ) (hU : U.val=quad u v w z) (hV : duo e f=duo i j)
    (ha : u+v+w+z=A) (hsum : i+j=E) (hk : i*j=K)
    (h₂ : 2*(b+c)=A^2-σ A) (h₃ : b-c=K-1-E*(A+E))
    (h₄ : C= -E-K*(A+E)) : Test σ A b c C K := by
  obtain ⟨A',b',c',C',q⟩ := d.expansion hs
  obtain ⟨hA,hB,-⟩ := d.first_coeffs hs q
  obtain ⟨hJ,hC⟩ := d.next_coeffs hs q
  have h : A'=A := hA.trans ((quad_sum hU).trans ha)
  have h' := (duo_sum hV).trans hsum
  have h'' := (duo_prod hV).trans hk
  rw [h] at hB
  rw [h,h'',add_assoc,h'] at hJ hC
  have hb : b'=b := by linear_combination (hB-h₂+2*(hJ-h₃))/4
  have hc : c'=c := by linear_combination (hB-h₂-2*(hJ-h₃))/4
  have ht := q.test
  rwa [h,h'',hb,hc,hC.trans h₄.symm] at ht

end Column
end Panel
end Fu

end Directions.BandGap.Lift
