module

public import Lift30.Background.Structure.BorderPathOrder

/-!
# All direction labels of a progression missing its second point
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
theorem missing_count (hw : ‖w‖=1) (hq : 2≤q) (hd : Distinct w (4*q+1)) :
    (punctured w q).card=2*q+1 := by
  have hz := unit_ne hw
  have hf : Distinct w (2*q+2) := fun _ hj hl => hd _ hj (by omega)
  rw [punctured_erase hz hf,card_erase_of_mem (mem_arc.mpr ⟨1,by omega,pow_one _⟩),
    hd.card hz (by omega)]
  omega

theorem pair_add (hq : 2≤q) (hi : 2 ≤ i) (hl : i≤4*q+1) :
    ∃ j≤2*q+1, j≠1 ∧ ∃ k≤2*q+1, k≠1 ∧ j≠k ∧ j+k=i := by
  by_cases h : i≤2*q+1
  · exact ⟨0,by omega,by omega,i,h,by omega,by omega,by omega⟩
  by_cases hh : i=2*q+2
  · exact ⟨2,by omega,by omega,2*q,by omega,by omega,by omega,by omega⟩
  exact ⟨2*q+1,by omega,by omega,i-(2*q+1),by omega,by omega,by omega,by omega⟩

theorem missing_labels (hw : ‖w‖=1) (hq : 2≤q) (hd : Distinct w (4*q+1)) :
    products (punctured w q)=tile w (w^2) (4*q) := by
  ext x
  rw [mem_products (punctured_unit hw),mem_tile]
  constructor
  · rintro ⟨y,hy,z,hz,he,rfl⟩
    obtain ⟨i,hi,h₁,rfl⟩ := punctured_mem.mp hy
    obtain ⟨j,hj,h₂,rfl⟩ := punctured_mem.mp hz
    have hh : i≠j := fun h => he (by rw [h])
    exact ⟨i+j-2,by omega,by rw [←pow_add,←pow_add,Nat.add_sub_of_le (by omega)]⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨j,hj,h₁,k,hk,h₂,hn,he⟩ := pair_add hq (show 2≤2+i by omega) (by omega)
  exact ⟨_,punctured_mem.mpr ⟨j,hj,h₁,rfl⟩,_,punctured_mem.mpr ⟨k,hk,h₂,rfl⟩,
    fun h => hn (hd.inj (unit_ne hw) (by omega) (by omega) h),by rw [←pow_add,he,pow_add]⟩

theorem missing_total (hw : ‖w‖=1) (hq : 2≤q) (hd : Distinct w (4*q+1)) :
    (products (punctured w q)).card=4*q := by
  rw [missing_labels hw hq hd,tile_size hd (unit_ne hw) (pow_ne_zero _ (unit_ne hw)) (by omega)]

end Turn.Margin

end Directions
