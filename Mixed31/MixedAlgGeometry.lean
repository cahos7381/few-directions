/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedAlgExact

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

theorem Configuration.algebraic_frames (h : Configuration T p z u q)
    (hi : IsAlgebraic ℚ u) (hq : AlgebraicIndependent ℚ q) :
    ∃ v : Fin (Toric.rank T p z) → ℂ,
      ∀ A : Finset ℂ, 2≤A.card →
        Nonempty (Neigh.Frame ℚ⟮u⟯ u q v A 4 (excess A T)) := by
  have := isAlgebraic_adjoin_simple hi.isIntegral
  obtain ⟨v,hv,_,hl⟩ := Toric.selection T p z
  rw [algebraic_field h] at hl
  obtain ⟨off,hoff⟩ := h.into
  exact ⟨v,fun A ha => ⟨⟨hq.extendScalars _,hl,
    fun i => (h.samples_move ha).2 _ (hv i),
    Inactive.images A T p,h.base_mem A,Toric.target h.toBase ha,off,hoff A⟩⟩⟩

theorem Configuration.base_ne (h : Configuration T p z u q) : u ≠ 0 := by
  simpa [axes] using h.ax_ne 0

theorem Configuration.algebraic_lower (h : Configuration T p z u q)
    (hi : IsAlgebraic ℚ u) (hq : AlgebraicIndependent ℚ q)
    (ha : a < constant d (Toric.rank T p z) u) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℂ, A.card=k →
      a < score (d+1) k (excess A T) := by
  obtain ⟨v,hv⟩ := h.algebraic_frames hi hq
  filter_upwards [eventually_ge_atTop 2,lower_algebraic d _ 4 h.base_ne hi
    (mem_adjoin_simple_self ℚ u) ha] with k hk he A hA
  exact he hA (hv A (by omega)).some

theorem Configuration.algebraic_upper (h : Configuration T p z u q)
    (hi : IsAlgebraic ℚ u) (W : Finset ℂ) (ha : constant d (Toric.rank T p z) u < a) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      score (d+1) k (excess A T) < a := by
  rw [constant_eq] at ha
  refine decode_upper h.toBase ?_ W ha
  intro y hy V
  obtain ⟨v,hv⟩ := h.generators
  have he : ((Units.mk0 _ (h.ax_ne 0)):ℂ) = u := by simp [axes]
  have hz := Height.primitive_root hi
  filter_upwards [MixedMahler.affine (Height.primitive_nonzero _)
      (q:=fun i => Units.mk0 _ (h.ax_ne i)) (by rw [he];exact hz)
      v h.allowed_axes hv hy V.card] with k hk
  exact hk V le_rfl

/-- The constant also covers the zero-rank and torsion degeneracies. -/
theorem Configuration.algebraic_limit (h : Configuration T p z u q)
    (hi : IsAlgebraic ℚ u) (hq : AlgebraicIndependent ℚ q) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => ((leastExcess T k (mark k):ℝ)/k)^(d+1)*log k)
      atTop (𝓝 (Toric.rank T p z * log (weightedMass u) *
        ((d:ℝ)+1)^(d+1)/(d+1).factorial)) :=
  geometry_limit T (d:=d+1) (a:=constant d (Toric.rank T p z) u)
    (fun _ ha => h.algebraic_lower hi hq ha) (fun _ ha => h.algebraic_upper hi _ ha) mark


end Mixed

end ComplexGap

end Directions.Critical
