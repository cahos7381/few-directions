/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.MixedOverhead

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

theorem Configuration.upper (h : Configuration T p z (b:ℂ) q) (hb : 2 ≤ b)
    (W : Finset ℂ) (ha : MixedSharp.rate d (Toric.rank T p z) b < a) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      score (d+1) k (excess A T) < a := by
  refine decode_upper h.toBase ?_ W ha
  intro y hy V
  obtain ⟨v,hv⟩ := h.generators
  have hq : ((Units.mk0 _ (h.ax_ne 0)):ℂ) = b := by simp [axes]
  filter_upwards [MixedSharp.affine (by omega : 1≤b)
      (q:=fun i => Units.mk0 _ (h.ax_ne i)) hq v h.allowed_axes hv hy V.card] with k hk
  exact hk V le_rfl

/-- All line-external templates with the indicated relative heights.
The number of points per height may vary. -/
theorem Configuration.limit (h : Configuration T p z (b:ℂ) q) (hn : ¬Flat T)
    (hi : AlgebraicIndependent ℚ q) (hb : 2≤b) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => ((leastExcess T k (mark k):ℝ)/k)^(d+1)*log k)
      atTop (𝓝 (Toric.rank T p z * log b * ((d:ℝ)+1)^(d+1)/(d+1).factorial)) := by
  have he : MixedSharp.rate d (Toric.rank T p z) b =
      Toric.rank T p z * log b * ((d:ℝ)+1)^(d+1)/(d+1).factorial := by
    unfold MixedSharp.rate MixedSharp.coefficient
    push_cast
    ring
  rw [←he]
  exact geometry_limit T (d:=d+1) (fun _ ha => h.lower hn hi hb ha)
    (fun _ ha => h.upper hb _ ha) mark


end Mixed

end ComplexGap

end Directions.Critical
