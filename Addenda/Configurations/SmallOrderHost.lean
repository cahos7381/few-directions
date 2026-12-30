module

public import Addenda.Configurations.SmallOrderName

/-!
# Arithmetic eligibility agrees with an affine image having the prescribed data
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.SmallOrders

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging Turn.Frequency
variable {n m i j k l h N J M d b r : ℕ} {A B C : Finset ℕ} {P Q : Finset ℂ}
  {F : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {ι κ : Type} {a : ι} {c : κ} {f g : ι → ℝ} {y : κ → ℝ}
  {z w : ι → ℤ} {v : κ → ℤ} {e : ι ≃ κ}
variable {p q : Fin n} {x : Fin n → ℝ} {u : Fin n → ℤ}

abbrev eligible (m k N : ℕ) (A : Finset ℕ) :=
  (Residue.labels N A).card=m ∧ Residue.row N A k

theorem eligible_of_host (hn : 5≤n) (ha : A∈indices n N) (hp : member n (gapData m 0 k) P)
    (he : P.image F=A.image (Residue.vertex N)) : eligible m k N A := by
  obtain ⟨hc,hq,hx,hm,hk⟩ := hp
  have hP : Regular P := ⟨hq.general,hx⟩
  have hu : UnitSet (P.image F) := by rw [he];exact Residue.unit_image N A
  have hr := n_lower hP (by omega)
  have hh := Copy.adjacent hP hu (i:=0) (by omega)
  have ht := denominator ha
  have hs := (mem_indices.mp ha).1
  refine ⟨?_,(Residue.row_iff ht hs).mpr ?_⟩
  · rw [←Residue.label_count ht hs,←he,prod_card,←card_lines,card_lines_affine,hm]
  rwa [he,hk] at hh

theorem host_of_eligible (ha : A∈indices n N) (he : eligible m k N A) :
    ∃ (P : Finset ℂ) (F : PlaneMap),member n (gapData m 0 k) P ∧
      P.image F=A.image (Residue.vertex N) := by
  obtain ⟨hs,hc,_⟩ := mem_indices.mp ha
  have hn := denominator ha
  have hu := Residue.unit_image N A
  obtain ⟨F,hx,hv⟩ := ((Residue.row_iff hn hs).mp he.2).realize hu
  refine ⟨_,F.symm,⟨?_,?_,hx,?_,hv⟩,?_⟩
  · rw [card_image_of_injective _ F.injective,card_image_of_injOn (Residue.inject hs),hc]
  · exact ellipse_back (affineClass_image F _) ⟨AffineEquiv.refl ℝ ℂ,hu⟩
  · rw [card_lines_affine,card_lines,←prod_card,Residue.label_count hn hs]
    exact he.1
  simp [image_image,Function.comp_def]

end Turn.SmallOrders

end Directions
