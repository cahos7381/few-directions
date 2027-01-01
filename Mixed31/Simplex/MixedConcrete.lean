/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Simplex.MixedStar

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Real Label
open scoped Pointwise Topology
variable {d r b k e C L : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ} {a κ ρ : ℝ}

open Two
variable {u x : ℂ} {S : Finset Chart} {W : Finset ℂ} {w : ℕ}

theorem star_lower (d : ℕ) (hr : 0<r) (hb : 2≤b) (ha : a < MixedSharp.rate d r b) :
    ∀ᶠ k : ℕ in atTop, ∀ {q : Fin d → ℂ} {v : Fin r → ℂ} {A : Finset ℂ},
      AlgebraicIndependent ℚ q → LinearIndependent (Label.field q) v → A.card=k →
        a < (((joint (star b q v) A).card:ℝ)/k)^(d+1)*log k := by
  filter_upwards [lower d hr hb 1 ha] with k hk q v A hi hv hA
  exact hk hA (starFrame b hi hv A)

theorem boundary_eq (b : ℕ) (q : Fin d → ℂ) (A : Finset ℂ) :
    MixedSharp.boundary b q A =
      (joint (star b q (fun _ : Fin 1 => 1)) A).card := by
  rw [MixedSharp.boundary_eq]
  congr 2


theorem lower_one (d : ℕ) (hb : 2 ≤ b) (ha : a < MixedSharp.constant d b) :
    ∀ᶠ k : ℕ in atTop, ∀ {q : Fin d → ℂ} {A : Finset ℂ}, AlgebraicIndependent ℚ q →
      A.card=k → a < ((MixedSharp.boundary b q A:ℝ)/k)^(d+1)*log k := by
  rw [← MixedSharp.one_rate] at ha
  filter_upwards [star_lower d one_pos hb ha] with k hk q A hi hA
  rw [boundary_eq]
  exact hk hi (linearIndependent_unique_iff.mpr one_ne_zero) hA

theorem doubling_lower (ha : a < 2*log 2) :
    ∀ᶠ k : ℕ in atTop, ∀ {q : ℂ} {A : Finset ℂ}, Transcendental ℚ q → A.card=k →
      a < ((((A.image (·+1) ∪ A.image ((2:ℂ)*·) ∪ A.image (q*·)) \ A).card:ℝ)/k)^2*log k := by
  have h : MixedSharp.constant 1 2=2*log 2 := by norm_num [MixedSharp.constant,Nat.factorial];ring
  filter_upwards [lower_one 1 le_rfl (ha.trans_eq h.symm)] with k hk q A hi hA
  have ht : AlgebraicIndependent ℚ (fun _ : Fin 1 => q) :=
    algebraicIndependent_unique_type_iff.mpr hi
  simpa [MixedSharp.boundary] using hk ht hA


end Mixed

end ComplexGap

end Directions.Critical
