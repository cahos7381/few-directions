/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedGeometry
public import Mixed31.Boundary.MNAlgebraic
public import Mixed31.Algebraic.MixAlgUpper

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

open Fibres Levels IntermediateField
variable {T : Finset Point} {p z : Point}

variable {K : IntermediateField ℚ ℂ}

def weight (d r : ℕ) (ρ : ℝ) := (r:ℝ)*ρ*((d:ℝ)+1)^(d+1)/(d+1).factorial

def constant (d r : ℕ) (u : ℂ) := weight d r (log (weightedMass u))

theorem pick {M : ℝ} (h : 0 ≤ a) (hm : 0 ≤ M) (ha : a < M*ρ) :
    0< M ∧ ∃ σ : ℝ, 0 < σ ∧ σ < ρ ∧ a < M*σ := by
  have hM : 0 < M := lt_of_le_of_ne hm (fun hz => by
    rw [←hz,zero_mul] at ha
    exact ha.not_ge h)
  rw [mul_comm] at ha
  obtain ⟨σ,hσ,hρ⟩ := exists_between ((div_lt_iff₀ hM).mpr ha)
  exact ⟨hM,σ,lt_of_le_of_lt (div_nonneg h hm) hσ,hρ,
    by rw [mul_comm];exact (div_lt_iff₀ hM).mp hσ⟩

theorem score_nonneg (d k n : ℕ) : 0 ≤ score d k n :=
  mul_nonneg (by positivity) (log_natCast_nonneg k)

theorem lower_algebraic (d r C : ℕ) (hu : u ≠ 0) (hi : IsAlgebraic ℚ u)
    (hk : u∈K) (ha : a < constant d r u) :
    ∀ᶠ k : ℕ in atTop, ∀ {q : Fin d → ℂ} {v : Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
      A.card=k → Neigh.Frame K u q v A C e → a < score (d+1) k e := by
  by_cases h : a<0
  · exact .of_forall fun _ _ _ _ _ _ _ => h.trans_le (score_nonneg ..)
  have hh (ρ : ℝ) : weight d r ρ = weight d r 1 * ρ := by unfold weight;ring
  rw [constant,hh] at ha
  obtain ⟨hm,σ,hs,hlt,hσ⟩ := pick (not_lt.mp h) (by unfold weight;positivity) ha
  have hr : 0<r := Nat.pos_of_ne_zero (by rintro rfl; simp [weight] at hm)
  rw [←hh] at hσ
  obtain ⟨E,hE,hc⟩ := Neigh.algebraic_certificates d r C hu hi hk hs hlt
  filter_upwards [simplex d (mul_pos (Nat.cast_pos.mpr hr) hs) hE.le hσ]
    with k hh q v A e hA hf
  exact hh hA (hc hf)


end Mixed

end ComplexGap

end Directions.Critical
