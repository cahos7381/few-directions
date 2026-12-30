module

public import Addenda.Configurations.MissedTransfer

/-!
# A bounded integer decision for the existence of exceptions at every vacancy count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Missed

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid Turn.Copy
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
    {n m i j k l N J : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ}


def outside (n m k : ℕ) := ∃ (P : Finset ℂ) (i : ℕ),
  P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧ (lines P).card=m ∧
  i+1<m ∧ vacancies P i=k ∧ ¬FitsOrder P m

def checkOutside (n m k : ℕ) : Bool :=
  (List.range (ceilingSize (n+1)+1)).any (fun N => decide (m<N) && Residue.checkOrder n m k N)

theorem at_zero (ho : ExactOrder P N) (hx : Set.InjOn Complex.re ↑P)
    (hi : i+1<(lines P).card) :
    Realized P.card (lines P).card (vacancies P i) N := by
  obtain ⟨F,hF⟩ := ho.fits
  have he := ho.fits.ellipse ho.1
  have hP : Regular P := ⟨he.general,hx⟩
  have hu : UnitSet (P.image F) := fun _ hz => roots_unit ho.1 (hF hz)
  obtain ⟨L,hx',hv⟩ := (Copy.adjacent hP hu hi).realize hu
  have h := Margin.exact_image (Margin.exact_image ho F) L
  exact ⟨_,by rw [card_image_of_injective _ L.injective,card_image_of_injective _ F.injective],
    h.fits.ellipse h.1,hx',by rw [card_lines_affine,card_lines_affine],hv,h⟩

theorem bounded (hn : 5≤n) :
    outside n m k ↔ ∃ N,m<N ∧ N≤ceilingSize (n+1) ∧ Realized n m k N := by
  constructor
  · rintro ⟨P,i,rfl,he,hx,rfl,hi,rfl,hf⟩
    obtain ⟨N,hl,hb,G,D,o,h⟩ := exceptional he hx hn hf
    have hv := at_zero h o.new.sep (i:=i) (by rwa [o.count])
    rw [card_image_of_injOn o.inj,o.count,o.gaps] at hv
    exact ⟨N,hl,hb,hv⟩
  rintro ⟨N,hl,_,P,rfl,he,hx,rfl,hv,ho⟩
  have hm := n_lower (P:=P) ⟨he.general,hx⟩ (by omega)
  exact ⟨P,0,rfl,he,hx,rfl,by omega,hv,fun hf => hl.not_ge (ho.min (by omega) hf)⟩

theorem test_outside (hn : 5≤n) : checkOutside n m k=true ↔ outside n m k := by
  simp only [checkOutside,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,Bool.and_eq_true,
    decide_eq_true_eq,Residue.test_order hn,bounded hn]
  exact exists_congr (fun _ => and_left_comm)

end Turn.Missed

end Directions
