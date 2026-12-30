module

public import Lift30.Background.Rigidity.PrismHoles

/-!
# Recovering the order of a missing direction ratio from the ambient polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}

theorem coords_double (U : Finset ℂˣ) : coords (U*U)=coords U*coords U := by
  ext z
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
    exact mem_mul.mpr ⟨_,mem_coords.mpr ha,_,mem_coords.mpr hb,rfl⟩
  intro ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  exact mem_coords.mpr (mul_mem_mul hu hv)

theorem complete_period {U : Finset ℂˣ} (hp : 0<N) (he : coords U=roots N) :
    U.mulStabilizer=U := by
  have h₁ : (1:ℂˣ)∈U := mem_coords.mp (he.symm.subset (one_mem_roots hp))
  have hn : U.Nonempty := ⟨_,h₁⟩
  apply Subset.antisymm ((subset_mul_right _ h₁).trans (mul_mulStabilizer_eq_self hn).subset)
  intro z hz
  rw [mem_mulStabilizer_iff hn]
  have h : z • U=translate z U := by ext;rw [mem_smul_finset,mem_translate_iff];rfl
  rw [h]
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) (card_translate ..).ge
  intro x hx
  exact mem_coords.mp (he.symm.subset (mul_mem_roots hp (he.subset (mem_coords.mpr hz))
    (he.subset (mem_coords.mpr hx))))

namespace Border
variable (e : Border S N)
include e

theorem ratio (ha : a∈absent S N) (hb : b∈absent S N) (hne : a≠b) :
    Odd (orderOf (b/a)) ∧ 1<orderOf (b/a) ∧ orderOf (b/a)∣N := by
  obtain ⟨U,hU⟩ := exists_lift e.unit
  subst S
  have he := (coords_double U).trans e.full
  have hq : ∀ z∈absent (coords U) N, ∃ u∈missing U, (u:ℂ)=z := by
    intro z hz
    obtain ⟨hz,hm⟩ := mem_sdiff.mp hz
    rw [←he] at hz
    rw [unit_products e.unit] at hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact ⟨_,mem_sdiff.mpr ⟨hu,fun h => hm (mem_coords.mpr h)⟩,rfl⟩
  obtain ⟨v,hv,rfl⟩ := hq _ ha
  obtain ⟨w,hw,rfl⟩ := hq _ hb
  have f : EdgeCase U := by
    refine ⟨e.unit,?_,⟨v,hv⟩⟩
    have hc := e.count
    have hs := e.size
    rw [card_lines,card_codes_units e.unit] at hc
    rw [card_coords] at hs
    omega
  have hp : (U*U).mulStabilizer.card=N := by
    rw [complete_period e.pos he,←card_coords,he,card_roots e.pos]
  obtain ⟨-,ho,hl,hd⟩ := f.shell.exceptional_ratio (by rw [hp];exact e.large)
    hv hw (ne_of_apply_ne Units.val hne)
  rw [hp] at hd
  rw [←Units.val_div_eq_div_val,orderOf_units]
  exact ⟨ho,hl,hd⟩

end Border

end Turn.Rim

end Directions
