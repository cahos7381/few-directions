module

public import Addenda.Configurations.SevenShrink

/-!
# Reduction of the table to orders at most sixty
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
namespace Seven

open Atoms Frequency

variable {φ : Mark → ℂ} {K : ℕ} {i j : Mark} {S T : Finset Mark}


theorem recursion (hl : 7 ≤ h) (he : Even h) (ht : 3 ∣ h) :
    3*table h + 4*index h 60 + 4*index h 42 + 3*table (index h 6) =
    4*h + 3*table (index h 60) + 3*table (index h 42) + 4*index h 6 := by
  have hh : 0 < h := by omega
  have hd : Twin.Admissible h 1 := ⟨⟨by decide,by omega⟩,he,by decide,by omega⟩
  have hv := hd.valid
  have q := figure_pair (A := roots h) (fun _ hx => roots_unit hh hx) hv.general hv.nz hv.off
  have g : Grid (figure (roots h) (Twin.pole h 1)) (roots h) (Twin.pole h 1) h :=
    ⟨q,by rw [card_roots hh];exact hl,hh,he,Subset.refl _,hv.axis⟩
  have h₀ : (remainder (roots h) (Twin.pole h 1)).card = table h := by
    rw [test_eq q (by rw [card_roots hh];omega) (Subset.refl _),hd.axis_eq,pow_one,
      table,ite_eq_right hh.ne']
  obtain ⟨h₁,h₂⟩ := shrink_to g (by decide : 0 < 60) (by decide)
  obtain ⟨h₃,h₄⟩ := shrink_to g (by decide : 0 < 42) (by decide)
  obtain ⟨h₅,h₆⟩ := shrink_to g (by decide : 0 < 6) (by decide)
  have hf := complete g ht
  rwa [h₀,h₁,h₂,h₃,h₄,h₅,h₆] at hf

theorem large (h₆ : table 6 = 0) (h₁₂ : table 12 = 4) (h₃₀ : table 30 = 96)
    (h₄₂ : table 42 = 80) (h₆₀ : table 60 = 100) :
    table 84 = 100 ∧ table 210 = 368 ∧ table 420 = 580 := by
  have h₀ : table 0 = 0 := rfl
  have h₁ := recursion (by decide : 7 ≤ 84) (by decide) (by decide)
  have h₂ := recursion (by decide : 7 ≤ 210) (by decide) (by decide)
  have h₃ := recursion (by decide : 7 ≤ 420) (by decide) (by decide)
  change 3*table 84 + 4*12 + 4*0 + 3*table 0 = 4*84 + 3*table 12 + 3*table 0 + 4*0 at h₁
  change 3*table 210 + 4*30 + 4*42 + 3*table 6 = 4*210 + 3*table 30 + 3*table 42 + 4*6 at h₂
  change 3*table 420 + 4*60 + 4*0 + 3*table 0 = 4*420 + 3*table 60 + 3*table 0 + 4*0 at h₃
  omega

end Seven
end Triple

end Trace

end Directions
