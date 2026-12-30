module

public import Addenda.Limits.DualRowExtract

/-!
# Sizes, products and normalized roots
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.DoubleArc

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
variable (o : Duo A g c p q)
include o

theorem Duo.nz : g≠0 := unit_ne o.gen

theorem Duo.cnz : c≠0 := unit_ne o.other

theorem Duo.unit : UnitSet A := by
  intro x hx
  rw [o.runs] at hx
  rcases mem_twinSet.mp hx with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ <;>
    simp [norm_pow,o.gen,o.other]

theorem Duo.first : arc g p⊆A := o.runs.symm ▸ (subset_union_left ..)

theorem Duo.second (hj : j<q) : c*g^j∈A := by
  rw [o.runs]
  exact mem_twinSet.mpr (.inr ⟨_,hj,rfl⟩)

theorem Duo.simple :
    (arc g p).card=p ∧ (arc g q).card=q ∧ Disjoint (arc g p) ((arc g q).image (c*·)) := by
  have he := o.size
  rw [o.runs,twinSet] at he
  have hi := card_union_add_card_inter (arc g p) ((arc g q).image (c*·))
  rw [card_image_of_injective _ (mul_right_injective₀ o.cnz)] at hi
  have := arc_card_le g p
  have := arc_card_le g q
  rw [disjoint_iff_inter_eq_empty,←card_eq_zero]
  omega

theorem Duo.apart (hi : i<p) (hj : j<q) : g^i≠c*g^j := by
  intro he
  exact disjoint_left.mp o.simple.2.2 (mem_arc.mpr ⟨i,hi,he⟩)
    (mem_image_of_mem _ (mem_arc.mpr ⟨j,hj,rfl⟩))


theorem Duo.one : 1∈A := by
  have := o.len
  exact o.first (mem_arc.mpr ⟨0,by omega,pow_zero _⟩)

theorem Duo.base_mem : g∈A := by
  have := o.len
  exact o.first (mem_arc.mpr ⟨1,by omega,pow_one _⟩)

theorem Duo.offset : c∈A := by
  simpa using o.second (j:=0) (by have := o.short;omega)

theorem Duo.in_host (ho : FitsOrder A N) (hN : 0<N) : A⊆roots N := by
  obtain ⟨F,hF⟩ := ho
  have := o.len
  have := o.short
  exact fun _ hx => (mem_roots hN).mpr
    (normalized_power hN (by rw [o.size];omega) o.unit o.one hx hF)

theorem Duo.different : Distinct g p := by
  intro i hi hl hi'
  have hinj := card_image_iff.mp (show (arc g p).card=(range p).card by rw [card_range,o.simple.1])
  have := @hinj i (mem_range.mpr hl) 0 (mem_range.mpr (by omega)) (hi'.trans (pow_zero _).symm)
  omega

theorem Duo.labels : products A=bands g c p q := by
  rw [o.runs]
  exact twin_bands (o.runs ▸ o.unit) o.different o.nz o.cnz le_rfl o.lower
    (by have := o.len;omega) o.short (fun _ hi _ hj => o.apart hi hj)

theorem Duo.mixed : Shapes.tile g c (p+q-1)⊆products A := by
  rw [o.labels,bands]
  exact (subset_union_right ..).trans (subset_union_left ..)

end Turn.DoubleArc

end Directions
