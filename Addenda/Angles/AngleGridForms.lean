module

public import Addenda.Angles.AngleGridSigns

/-!
# A finite family containing every signed comparison and each coordinate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}

def rows (n : ℕ) :=
  (Fintype.piFinset fun _ : Fin (n+1) => Finset.Icc (-2:ℤ) 2).filter fun r => band (r ∘ Fin.succ)

theorem spike_zero : spike (0 : Fin n → ℤ) := by simp [spike]

theorem spike_single (i : Fin (n+1)) : spike (Pi.single i 1 ∘ Fin.succ : Fin n → ℤ) := by
  intro j hj
  have he : j.succ=i := by_contra fun h => hj (by simp [h])
  exact ⟨by simp [he],fun l hl => by simp [←he,hl]⟩

theorem band_spike (h : spike u) : band u :=
  ⟨u,0,⟨u,0,h,spike_zero,(sub_zero _).symm⟩,⟨0,0,spike_zero,spike_zero,by simp⟩,(add_zero _).symm⟩

theorem edge_neg (h : edge u) : edge (-u) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ⟨b,a,hb,ha,neg_sub ..⟩

theorem band_neg (h : band u) : band (-u) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ⟨-a,-b,edge_neg ha,edge_neg hb,neg_add ..⟩

theorem spike_small (h : spike u) (i : Fin n) : u i=0 ∨ u i=1 :=
  or_iff_not_imp_left.mpr fun hi => (h _ hi).1

theorem edge_small (h : edge u) (i : Fin n) : -1≤u i ∧ u i≤1 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  have := spike_small ha i
  have := spike_small hb i
  rw [Pi.sub_apply];omega

theorem band_small (h : band u) (i : Fin n) : -2≤u i ∧ u i≤2 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  have := edge_small ha i
  have := edge_small hb i
  rw [Pi.add_apply];omega

theorem good_row {r : Fin (n+1) → ℤ} (h : band (r ∘ Fin.succ)) (h₀ : |r 0|≤2) :
    r∈rows n := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩
  intro i
  rw [mem_Icc]
  cases i using Fin.cases with
  | zero => exact abs_le.mp h₀
  | succ i => exact band_small h i

theorem signed_row {r : Fin (n+1) → ℤ} (h : r∈rows n) : -r∈rows n := by
  obtain ⟨hu,hb⟩ := mem_filter.mp h
  have hl := mem_Icc.mp (Fintype.mem_piFinset.mp hu 0)
  exact good_row (band_neg hb) (by rw [Pi.neg_apply,abs_neg];exact abs_le.mpr hl)

theorem axis_row (i : Fin (n+1)) : Pi.single i 1∈rows n := by
  apply good_row (band_spike (spike_single i))
  rw [Pi.single_apply];split <;> decide

theorem signs (x : Fin (n+1) → ℝ) :
    ∃ z : Fin (n+1) → ℤ, |z 0|≤((n:ℤ)+1)*2^n ∧
      ∀ r∈rows n,(0≤up r ⬝ᵥ x ↔ 0≤up r ⬝ᵥ up z) := by
  obtain ⟨y,hy⟩ := scale_input x (rows n)
  have hh := positive_axes x (rows n) axis_row (fun i => signed_row (axis_row i))
  obtain ⟨z,hz,hb⟩ := integer_model (C:=id) (f:=unitCost x)
    (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2)
    (by intro i hi;unfold unitCost;split_ifs <;> decide) hh hy
  exact ⟨z,hb,fun r hr => keeps_sign hz hr (signed_row hr)⟩

end AngleGrid

end Directions
