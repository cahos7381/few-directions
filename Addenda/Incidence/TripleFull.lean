module

public import Addenda.Incidence.TripleEight

/-!
# Exact old-axis counts for complete regular polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark}

theorem full_core (hh : 0 < h) (he : Even h) : core (roots h) = roots h :=
  filter_eq_self.mpr fun _ hx => Moving.neg_root hh he hx

namespace Grid

variable (g : Grid O (roots h) u h)
include g

theorem diam_full : (diameters (roots h)).card = h/2 := by
  have ht := core_size g.pair.zero
  rw [full_core g.pos g.even,card_roots g.pos] at ht
  omega

theorem edges_full : (edges (roots h) (code u)).card = 2*(h/4) := by
  have hs := edge_cap g.pair.zero (code u)
  have hd := edge_defect g.pos g.even (Subset.refl _) g.old
  have he := g.pair.overlap_card
  rw [full_core g.pos g.even] at he
  rw [card_roots g.pos] at hs hd
  have hm := Nat.even_iff.mp g.even
  omega

theorem full_formula (ho : O \ roots h = {u,-u}) :
    count O 6 + h/4 = (h/2).choose 2 + (2*(h/4)).choose 2 + (remainder (roots h) u).card := by
  have ht := g.pair.decompose_core g.large ho
  rw [full_core g.pos g.even,g.edges_full,g.diam_full] at ht
  omega

theorem formula_without_three (ho : O \ roots h = {u,-u}) (ht : ¬3 ∣ h) :
    count O 6 + h/4 = (h/2).choose 2 + (2*(h/4)).choose 2 := by
  have hf := g.full_formula ho
  rwa [g.pair.no_remainder (by have := g.large;omega) g.pos (Subset.refl _) g.old
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr ht),card_empty,add_zero] at hf

theorem formula_eight (ho : O \ roots h = {u,-u}) (he : 8 ∣ h) :
    12*count O 6 + 9*h = 3*h^2 + (if 3 ∣ h then 16*h else 0) := by
  have hf := g.full_formula ho
  have h₁ : h = 4*(h/4) := by omega
  rw [show h/2=2*(h/4) by omega] at hf
  have h₂ : 2*(2*(h/4)).choose 2 + 2*(h/4) = (2*(h/4))^2 := Numeric.choose _
  have h₃ : h^2 = 4*(2*(h/4))^2 := by
    calc
      h^2 = (4*(h/4))^2 := congrArg (·^2) h₁
      _ = _ := by ring
  split
  · rename_i ht
    have := g.full_eight he ht
    omega
  rename_i ht
  have := g.formula_without_three ho ht
  rw [show h/2=2*(h/4) by omega] at this
  omega

end Grid

end Triple

end Trace

end Directions
