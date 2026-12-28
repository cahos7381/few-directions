module

public import Directions.NearMinimum.WirePolygon

/-!
# Choosing the minimum run length in terms of the direction surplus
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {α β C T D L : ℕ}

def span (k : ℕ) := 1000*(k+10)

structure RangeOK (s α β C n k : ℕ) : Prop where
  size : 256*C^3*span k≤n
  main : (128*C)^s*(2*span k)^(s-2*α)≤n^(s-β)

theorem fit_scale (hI : Rich.Input s α β C) (hb : β≤s) (h : RangeOK s α β C n k) :
    ∃ r, Adequate s α β C n r ∧ 1000*r*(k+10)≤n := by
  have hd : 0<span k := by unfold span;omega
  have hc : 1≤C^3 := Nat.one_le_pow _ _ (by have := hI.min;omega)
  have hm := h.size
  have he : span k≤n := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<256*C^3)) hm
  let r := n/span k
  have hr : 256*C^3≤r := (Nat.le_div_iff_mul_le hd).mpr hm
  have hn := Nat.div_mul_le_self n (span k)
  have hu : n≤r*(2*span k) := by
    have ht : n<(r+1)*span k := Nat.div_lt_iff_lt_mul hd |>.mp (by unfold r;omega)
    have hv : r+1≤r*2 := by omega
    exact ht.le.trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ hv)
  refine ⟨r,⟨by omega,?_⟩,?_⟩
  · have h₁ := hI.exp
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0<2*span k) (s-2*α))
    calc
      _ = (128*C)^s*(2*span k)^(s-2*α)*n^β := by ring
      _ ≤ n^(s-β)*n^β := Nat.mul_le_mul_right _ h.main
      _ = n^(s-2*α)*n^(2*α) := by rw [←pow_add,←pow_add,Nat.sub_add_cancel hb,Nat.sub_add_cancel (by omega)]
      _ ≤ (r*(2*span k))^(s-2*α)*n^(2*α) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _)
      _ = _ := by rw [mul_pow]; ring
  change r*span k≤n at hn
  unfold span at hn
  exact (show 1000*r*(k+10)=r*(1000*(k+10)) by ring).trans_le hn

theorem polynomial_range (hI : Rich.Input s α β C) (hb : β≤s)
    (h : RangeOK s α β C P.card k) (hg : General P) (hm : (lines P).card≤P.card+k) :
    ∃ F : PlaneMap, P.image F ⊆ Directions.roots (lines P).card := by
  obtain ⟨r,hr,hl⟩ := fit_scale hI hb h
  obtain ⟨F,hF⟩ := shear_separates P
  have hp := card_image_of_injective P F.injective
  have hq := card_lines_affine F P
  have he : (slopeSet (P.image F)).card≤(P.image F).card+k :=
    le_trans card_image_le (by rwa [←card_lines,hq,hp])
  have hd : span k ≤ P.card :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (pow_pos (by have := hI.min;omega) 3))) h.size
  unfold span at hd
  have hu : Regular (P.image F) := ⟨hg.image_affine F,hF⟩
  rw [←hp] at hr hl
  obtain ⟨X,hx,ha⟩ := force_major hu he (by omega) hI hr hl
  obtain ⟨G,hi⟩ := polygon_of_major hu.gen (by omega) (by omega) hx.sub hx.conic ha.le
  rw [hq,image_image] at hi
  exact ⟨F.trans G,hi⟩

end Wiring

end Directions
