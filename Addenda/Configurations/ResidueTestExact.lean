module

public import Addenda.Configurations.ResidueTestRows

/-!
# Soundness and completeness of finite integer tests at any order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Residue

open Wiring Turn Phase Shapes Turn.Copy
variable {A B C : Finset ℕ} {P S T : Finset ℂ} {x y z : ℂ}
    {u n m i j k l N J s t b : ℕ} {F : PlaneMap}


open scoped Classical

theorem sound (hn : 5≤n) (h : checkOrder n m k N=true) : Realized n m k N := by
  obtain ⟨hN,A,ha,rfl,h₀,hp,rfl,hr⟩ := checkOrder_iff.mp h
  have he := (primitive_iff hN ha hn h₀).mp hp
  obtain ⟨F,hx,hv⟩ := ((row_iff hN ha).mp hr).realize (unit_image N A)
  have hh := Margin.exact_image he F
  refine ⟨_,?_,hh.fits.ellipse hN,hx,?_,hv,hh⟩
  · rw [card_image_of_injective _ F.injective,card_image_of_injOn (inject ha)]
  rw [card_lines_affine,card_lines,←prod_card,label_count hN ha]

theorem complete (hn : 5≤n) (h : Realized n m k N) : checkOrder n m k N=true := by
  obtain ⟨P,rfl,he,hx,rfl,rfl,ho⟩ := h
  have hP : Regular P := ⟨he.general,hx⟩
  obtain ⟨F,T,ht,hu,ha⟩ := as_circle he (by omega)
  have hu' : UnitSet (P.image F) := by rw [ht];exact hu
  have hc : 1∈P.image F := by rw [ht];exact mem_coords.mpr ha
  have hN := ho.1
  have hz := ho.fits.normal hN hn hu' hc
  obtain ⟨A,hA,hf⟩ := enumerate_roots hN hz
  have hb : A.card=P.card := by
    rw [←card_image_of_injOn (inject hA),hf,card_image_of_injective _ F.injective]
  have h₀ := (root_iff_zero hN hA).mp (by rwa [hf])
  refine checkOrder_iff.mpr ⟨hN,A,hA,hb,h₀,?_,?_,?_⟩
  · rw [primitive_iff hN hA (by omega) h₀,hf]
    exact Margin.exact_image ho F
  · rw [←label_count hN hA,hf,prod_card,←card_lines,card_lines_affine]
  have hm := n_lower hP (by omega)
  rw [row_iff hN hA,hf]
  exact adjacent hP hu' (by omega)

theorem test_order (hn : 5≤n) : checkOrder n m k N=true ↔ Realized n m k N :=
  ⟨sound hn,complete hn⟩

theorem test_some (hn : 5≤n) : checkSome n m k=true ↔ asks n m k := by
  rw [checkSome_iff,jamison_bounded_vacancy hn]
  exact exists_congr fun _ => and_congr Iff.rfl (test_order hn)

end Turn.Residue

end Directions
