module

public import Lift30.Background.Structure.BorderPathRibbon

/-!
# Separate runs and their three intervals of direction labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
namespace Ribbon
variable (o : Ribbon A g c p q)
include o

theorem nz : g≠0 := unit_ne o.gen

theorem cnz : c≠0 := unit_ne o.other

theorem unit : UnitSet A := by
  intro x hx
  rw [o.runs] at hx
  rcases mem_twinSet.mp hx with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ <;>
    simp [norm_pow,o.gen,o.other]

theorem first : arc g p⊆A := o.runs.symm ▸ (subset_union_left ..)

theorem second (hj : j<q) : c*g^j∈A := by
  rw [o.runs]
  exact mem_twinSet.mpr (.inr ⟨_,hj,rfl⟩)

theorem simple :
    (arc g p).card=p ∧ (arc g q).card=q ∧ Disjoint (arc g p) ((arc g q).image (c*·)) := by
  have he := o.size
  rw [o.runs,twinSet] at he
  have hi := card_union_add_card_inter (arc g p) ((arc g q).image (c*·))
  rw [card_image_of_injective _ (mul_right_injective₀ o.cnz)] at hi
  have := arc_card_le g p
  have := arc_card_le g q
  rw [disjoint_iff_inter_eq_empty,←card_eq_zero]
  omega

theorem apart (hi : i<p) (hj : j<q) : g^i≠c*g^j := by
  intro he
  exact disjoint_left.mp o.simple.2.2 (mem_arc.mpr ⟨i,hi,he⟩)
    (mem_image_of_mem _ (mem_arc.mpr ⟨j,hj,rfl⟩))

theorem long (hr : c=g^r ∨ c⁻¹=g^r) : Distinct g (2*(p+q)-1) := by
  intro j hj hk h₁
  apply o.order j hj (by omega)
  have ht : c∈roots j := by
    rcases hr with e|e
    · rw [e];exact power_root hj h₁ r
    rw [←inv_inv c,e]
    exact inv_mem_roots hj (power_root hj h₁ r)
  refine ⟨AffineEquiv.refl ℝ ℂ,?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  rw [o.runs] at hu
  rcases mem_twinSet.mp hu with ⟨l,-,rfl⟩|⟨l,-,rfl⟩
  · exact power_root hj h₁ _
  exact mul_mem_roots hj ht (power_root hj h₁ _)

end Ribbon


structure Bands (R : Finset ℂ) (g c : ℂ) (p q : ℕ) : Prop where
  left : innerRun g 1 p⊆R
  middle : tile g c (p+q-1)⊆R
  right : innerRun g c q⊆R
  size : R.card+2=2*(p+q)

theorem Ribbon.budget (o : Ribbon A g c p q) : Bands (products A) g c p q := by
  have hl := o.len
  have hs := o.short
  refine ⟨inner_label o.unit (by omega) (fun j hj => by
    rw [one_mul];exact o.first (mem_arc.mpr ⟨j,hj,rfl⟩)) o.simple.1 one_ne_zero,?_,
    inner_label o.unit hs (fun _ hj => o.second hj) o.simple.2.1 o.cnz,o.bound⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_tile.mp hx
  obtain ⟨j,hj,k,hk,rfl⟩ := middle_sum (by omega : 0<p) (by omega : 0<q) hi
  apply (mem_products o.unit).mpr
  exact ⟨_,o.first (mem_arc.mpr ⟨j,hj,rfl⟩),_,o.second hk,o.apart hj hk,
    by rw [pow_add,mul_left_comm]⟩

theorem Bands.reverse (b : Bands R g c p q) (hc : c≠0) :
    Bands (R.image ((c⁻¹)^2 * ·)) g c⁻¹ q p := by
  have hu : c⁻¹^2*c^2=1 := by rw [←mul_pow,inv_mul_cancel₀ hc,one_pow]
  refine ⟨?_,?_,?_,by rw [card_image_of_injective _
    (mul_right_injective₀ (pow_ne_zero _ (inv_ne_zero hc))),add_comm q];exact b.size⟩
  · intro x hx
    obtain ⟨i,hi,hl,rfl⟩ := mem_first.mp hx
    exact mem_image.mpr ⟨_,b.right (mem_innerRun.mpr ⟨i,hi,hl,rfl⟩),by
      rw [←mul_assoc,hu,one_mul]⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_tile.mp hx
    exact mem_image.mpr ⟨_,b.middle (mem_tile.mpr ⟨i,by omega,rfl⟩),by
      rw [pow_two,mul_assoc,inv_mul_cancel_left₀ hc]⟩
  intro x hx
  obtain ⟨i,hi,hl,rfl⟩ := mem_innerRun.mp hx
  exact mem_image.mpr ⟨_,b.left (mem_first.mpr ⟨i,hi,hl,rfl⟩),rfl⟩

end Turn.Margin

end Directions
