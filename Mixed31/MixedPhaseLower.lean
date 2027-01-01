/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Phases.MixedRotate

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

variable {f s : ℕ} {τ ζ : ℂ} {X : Finset ℂ}


def leading (d r : ℕ) (u : ℂ) (κ : ℝ) := (r:ℝ)*log (weightedMass u)*(d:ℝ)^d*κ

theorem phase_lower (r C L : ℕ) (hu : u ≠ 0) (hi : IsAlgebraic ℚ u)
    (hk : u∈K) (h₀ : 0∈B) (hgen : AddSubgroup.closure (B : Set (Grid (d+1))) = ⊤)
    (hκ : 0<κ) (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1)) atTop (𝓝 κ))
    (ha : a < leading (d+1) r u κ) :
    ∀ᶠ k : ℕ in atTop, ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
      {q : Fin d → ℂ} {v : ι → Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
      A.card=k → Neigh.PhaseFrame B K u q v A C L e → a < score (d+1) k e := by
  by_cases h : a<0
  · exact .of_forall fun _ _ _ _ _ _ _ _ _ _ => h.trans_le (score_nonneg ..)
  let P : ℝ := (r:ℝ)*(↑(d+1:ℕ):ℝ)^(d+1)*κ
  have he (ρ : ℝ) : r*ρ*(↑(d+1:ℕ):ℝ)^(d+1)*κ = P*ρ := by unfold P; ring
  rw [leading,he] at ha
  obtain ⟨hm,σ,hs,hlt,hσ⟩ := pick (not_lt.mp h) (by unfold P;positivity) ha
  have hr : 0<r := Nat.pos_of_ne_zero (by rintro rfl; simp [P] at hm)
  rw [←he] at hσ
  obtain ⟨E,hE,hc⟩ := Neigh.algebraic_phase_uniform d r C L hu hi hk hs hlt
  filter_upwards [Label.Blocks.lower (by omega) (mul_pos (Nat.cast_pos.mpr hr) hs)
    hE.le h₀ hgen hκ hg hσ] with k hh ι _ _ q v A e hA hf
  exact hh hA (hc hf)


end Mixed

end ComplexGap

end Directions.Critical
