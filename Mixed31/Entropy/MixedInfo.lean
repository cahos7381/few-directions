/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Entropy.MixedDeficit
public import Facets31.LabelMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed

/-! Mixed multiplicative directions. The first coordinate acts on
the filtration by integer powers of b. -/

open Fibres Real

variable {A : Finset ℂ} {d r : ℕ} {x : ℂ}

def factors (b : ℕ) (q : Fin d → ℂ) : Fin (d+1) → ℂ := Fin.cons (b:ℂ) q

def block (A : Finset ℂ) (b m : ℕ) (t x : ℂ) :=
  log (size A (chain t) x) - log (size A (chain ((b:ℂ)^m*t)) x)

def info (b m : ℕ) (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ)
    (n : Label.Grid (d+1)) (x : ℂ) :=
  ∑ j, block A b m (Label.mono (factors b q) n * v j) x

theorem size_subgroup {H J : AddSubgroup ℂ} (h : J≤H) (A : Finset ℂ) (x : ℂ) :
    size A J x ≤ size A H x :=
  Nat.cast_le.mpr (card_le_card (fun _ hy =>
    member.mpr ⟨(member.mp hy).1,h (member.mp hy).2⟩))

theorem block_nonneg (b m : ℕ) (t : ℂ) (hx : x∈A) : 0≤block A b m t x := by
  apply sub_nonneg.mpr
  apply log_le_log (size_pos _ hx)
  refine size_subgroup ?_ _ _
  simpa only [Nat.cast_pow] using chain_nested (b^m) t

theorem info_nonneg (b m : ℕ) (q : Fin d → ℂ) (v : Fin r → ℂ) (n : Label.Grid (d+1))
    (hx : x∈A) : 0 ≤ info b m q v A n x :=
  sum_nonneg fun _ _ => block_nonneg _ _ _ hx

end Directions.Critical.ComplexGap.Mixed
