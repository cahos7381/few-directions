/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.Occupancy.Coordinates
public import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Seven

open Complex

/-- The forty-eight primitive displacements of the 7 × 7 square, up to sign. -/
def entries : List (ℤ × ℤ) :=
  [(1,0),(-6,1),(-5,1),(-4,1),(-3,1),(-2,1),(-1,1),(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),
   (-5,2),(-3,2),(-1,2),(1,2),(3,2),(5,2),
   (-5,3),(-4,3),(-2,3),(-1,3),(1,3),(2,3),(4,3),(5,3),
   (-5,4),(-3,4),(-1,4),(1,4),(3,4),(5,4),
   (-6,5),(-4,5),(-3,5),(-2,5),(-1,5),(1,5),(2,5),(3,5),(4,5),(6,5),
   (-5,6),(-1,6),(1,6),(5,6)]

theorem entries_length : entries.length = 48 := rfl

def covers (x y : ℤ) (p : ℤ × ℤ) : Bool :=
  decide ((p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ x*p.2 = y*p.1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem all_displacements : ∀ x y : Fin 13,
    entries.any (covers ((x.val:ℤ)-6) ((y.val:ℤ)-6)) = true := by
  decide +kernel

theorem represented (x y : ℤ) (hx : -6 ≤ x ∧ x ≤ 6) (hy : -6 ≤ y ∧ y ≤ 6) :
    ∃ p ∈ entries, (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ x*p.2 = y*p.1 := by
  have hh := all_displacements ⟨(x+6).toNat,by omega⟩ ⟨(y+6).toNat,by omega⟩
  change entries.any (covers (↑(x+6).toNat-6) (↑(y+6).toNat-6)) = true at hh
  rw [show ((x+6).toNat:ℤ)-6 = x by omega,show ((y+6).toNat:ℤ)-6 = y by omega] at hh
  simpa only [List.any_eq_true,covers,decide_eq_true_eq] using hh

def point (p : ℤ × ℤ) : ℂ := ⟨p.1,p.2⟩

def grid : Finset ℂ :=
  (((Icc (0:ℤ) 6) ×ˢ (Icc (0:ℤ) 6))).image point

theorem point_injective : Function.Injective point := by
  intro x y h
  exact Prod.ext (by exact_mod_cast (show (x.1:ℝ)=y.1 from congrArg Complex.re h))
    (by exact_mod_cast (show (x.2:ℝ)=y.2 from congrArg Complex.im h))

theorem card : grid.card = 49 := by
  rw [grid,card_image_of_injective _ point_injective,card_product,Int.card_Icc]
  rfl

theorem mem_grid {z : ℂ} : z ∈ grid ↔
    ∃ i ∈ Icc (0:ℤ) 6, ∃ j ∈ Icc (0:ℤ) 6, point (i,j) = z := by
  simp only [grid,mem_image,mem_product,Prod.exists,and_assoc]
  exact ⟨fun ⟨a,b,ha,hb,he⟩ => ⟨a,ha,b,hb,he⟩,fun ⟨a,ha,b,hb,he⟩ => ⟨a,b,ha,hb,he⟩⟩

theorem upper : (lines grid).card ≤ 48 := by
  rw [card_lines]
  have hh : codes grid ⊆ entries.toFinset.image (fun p => code (point p)) := by
    intro w hw
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hw
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_grid.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_grid.mp hy
    simp only [mem_Icc] at hu hv ha hb
    obtain ⟨p,hp,hn,he⟩ := represented (u-a) (v-b) (by omega) (by omega)
    have hz : point p ≠ 0 := by
      intro h
      have h₁ := congrArg Complex.re h
      have h₂ := congrArg Complex.im h
      simp only [point,zero_re,zero_im,Int.cast_eq_zero] at h₁ h₂
      exact hn.elim (· h₁) (· h₂)
    refine mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,?_⟩
    symm
    rw [code_eq_iff_det (sub_ne_zero.mpr hxy) hz,det,sub_eq_zero]
    simp only [point,sub_re,sub_im]
    exact_mod_cast he
  exact (card_le_card hh).trans (card_image_le.trans
    (entries.toFinset_card_le.trans entries_length.le))

end Seven

end Directions.Critical
