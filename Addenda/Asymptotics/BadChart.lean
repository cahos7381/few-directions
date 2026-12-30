module

public import Addenda.Asymptotics.BadBox

/-!
# All eight reference factors occupy the corners of a unit cube
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

namespace Frame

variable (F : Frame)

def gauge (b : Bool) := if b then F.origin^3 else F.origin

theorem unit (b) : F.gauge b ≠ 0 := by
  unfold gauge
  split
  · exact pow_ne_zero _ F.nz
  exact F.nz

def charts (Y : Finset ℂ) (v : ℂ) := ∀ y ∈ Y, ∀ b : Bool,
    factor v (y,b) / F.gauge b ∈ F.lattice 0 1 1

theorem exists_chart (hh : 0 < h) (hy : Y ⊆ roots h) (hc : Y.card = 4) :
    ∃ F : Frame, F.charts Y (productOf Y) := by
  obtain ⟨t,x,y,z,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩ := card_eq_four.mp hc
  have hn (q) (hq : q ∈ ({t,x,y,z} : Finset ℂ)) := unit_ne (roots_unit hh (hy hq))
  have ht := hn t (by simp)
  have hx := hn x (by simp)
  have hy' := hn y (by simp)
  have hz := hn z (by simp)
  let F : Frame := ⟨t,x/t,y/t,z/t,ht,div_ne_zero hx ht,div_ne_zero hy' ht,div_ne_zero hz ht⟩
  have hp : productOf {t,x,y,z} = t*(x*(y*z)) := by simp [productOf,h₁,h₂,h₃,h₄,h₅,h₆]
  refine ⟨F,?_⟩
  intro r hr b
  rw [hp]
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> cases b
  · refine mem_image.mpr ⟨(0,0,0),by simp,?_⟩
    simp [factor,gauge,F,ht]
  · refine mem_image.mpr ⟨(1,1,1),by simp,?_⟩
    simp [factor,gauge,F];field_simp
  · exact mem_image.mpr ⟨(1,0,0),by simp,by simp [factor,gauge,F]⟩
  · refine mem_image.mpr ⟨(0,1,1),by simp,?_⟩
    simp [factor,gauge,F];field_simp
  · exact mem_image.mpr ⟨(0,1,0),by simp,by simp [factor,gauge,F]⟩
  · refine mem_image.mpr ⟨(1,0,1),by simp,?_⟩
    simp [factor,gauge,F];field_simp
  · exact mem_image.mpr ⟨(0,0,1),by simp,by simp [factor,gauge,F]⟩
  refine mem_image.mpr ⟨(1,1,0),by simp,?_⟩
  simp [factor,gauge,F];field_simp

end Frame

end Tangencies

end Trace

end Directions
