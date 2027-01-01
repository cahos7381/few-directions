/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.MixedConfig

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

theorem axes_range (u : ℂ) (q : Fin d → ℂ) :
    Set.range (axes u q) = {u} ∪ Set.range q := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact .inl (by simp [axes])
    | succ j => exact .inr ⟨j,by simp [axes]⟩
  rintro (hx|⟨j,rfl⟩)
  · exact ⟨0,by simp [axes,show x = u from hx]⟩
  exact ⟨j.succ,by simp [axes]⟩

theorem algebraic_field (h : Configuration T p z u q) :
    Toric.scalars (Toric.ratios T p) =
      restrictScalars ℚ (adjoin ℚ⟮u⟯ (Set.range q)) := by
  rw [h.scalar_eq, Label.field, axes_range, adjoin_adjoin_left]

theorem integer_field (h : Configuration T p z (b:ℂ) q) :
    Toric.scalars (Toric.ratios T p) = Label.field q := by
  rw [h.scalar_eq, Label.field, axes_range, adjoin_union]
  exact sup_eq_right.mpr (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
    (_root_.natCast_mem _ b)))

theorem Configuration.frames (h : Configuration T p z (b:ℂ) q)
    (hi : AlgebraicIndependent ℚ q) :
    ∃ v : Fin (Toric.rank T p z) → ℂ,
      ∀ A : Finset ℂ, 2≤A.card → Nonempty (Frame b q v A 4 (excess A T)) := by
  obtain ⟨v,hv,_,hl⟩ := Toric.selection T p z
  rw [integer_field h] at hl
  obtain ⟨off,hoff⟩ := h.into
  exact ⟨v,fun A ha => ⟨⟨hi,hl,fun i => (h.samples_move ha).2 _ (hv i),
    Inactive.images A T p,h.base_mem A,Toric.target h.toBase ha,off,hoff A⟩⟩⟩

theorem Configuration.lower (h : Configuration T p z (b:ℂ) q)
    (hn : ¬Flat T) (hi : AlgebraicIndependent ℚ q) (hb : 2 ≤ b)
    (ha : a < MixedSharp.rate d (Toric.rank T p z) b) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℂ, A.card=k →
      a < score (d+1) k (excess A T) := by
  obtain ⟨v,hv⟩ := h.frames hi
  filter_upwards [eventually_ge_atTop 2,Mixed.lower d (Toric.positive h.toBase hn) hb 4 ha]
    with k hk he A hA
  exact he hA (hv A (by omega)).some


end Mixed

end ComplexGap

end Directions.Critical
