/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Levels.LevelBase
public import Profile31.Fibres.FibreClassify

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

/-! Each transverse coordinate is a cheap translation at every size.
No bound on the number of levels is needed for the lower estimates. -/

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}

theorem Base.witness (h : Base T p z) (hn : ¬Flat T) : ∃ w∈T, determinant p z w ≠ 0 := by
  by_contra! hh
  apply hn
  intro u hu v hv w hw
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.distinct.symm)
  rw [mul_zero]
  have h₁ := hh u hu
  have h₂ := hh v hv
  have h₃ := hh w hw
  unfold determinant at *
  linear_combination (w.2-v.2) * h₁ + (u.2-w.2) * h₂ + (v.2-u.2) * h₃

theorem Base.positive (h : Base T p z) (hn : ¬Flat T) : 1≤dim T p z :=
  h.dim_pos (h.witness hn)

theorem Base.samples_move (h : Base T p z) (ha : 2≤A.card) :
    Action A (excess A T) (p.2/z.2) ∧
      ∀ x∈samples T p z, Step A (4*excess A T) x := by
  have hd := transversal_near ha h.ext h.first h.second
  refine ⟨⟨_,h.nonzero,hd⟩,?_⟩
  intro x hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  exact Step.commutator (div_ne_zero (h.ext _ h.first) (h.ext _ hw)) h.nonzero hd
    (transversal_near ha h.ext h.first hw)

theorem Base.algebraic_lower (h : Base T p z) (hi : IsAlgebraic ℚ (p.2/z.2))
    {a : ℝ} (ha : a < dim T p z*log (weightedMass (p.2/z.2))) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℂ, A.card=k → a < (excess A T:ℝ)*log k/k := by
  obtain ⟨v,hv,_,hi'⟩ := basis T p z
  filter_upwards [eventually_ge_atTop 2,rank_lower h.nonzero hi ha 4] with k hk hl A hA
  obtain ⟨hd,hs⟩ := h.samples_move (A:=A) (by omega)
  exact hl hA hd hi' fun i => hs _ (hv i)

theorem Base.transcendental_lower (h : Base T p z) (hn : ¬Flat T)
    (ht : Transcendental ℚ (p.2/z.2)) {a : ℝ} (ha : a < dim T p z) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℂ, A.card=k →
      a < (excess A T:ℝ)*log k/((k:ℝ)*log (log k)) := by
  obtain ⟨v,hv,_,hi'⟩ := basis T p z
  filter_upwards [eventually_ge_atTop 2,free_lower (h.positive hn) (by decide : 1≤4) ha]
    with k hk hl A hA
  obtain ⟨hd,hs⟩ := h.samples_move (A:=A) (by omega)
  exact hl hA ht hd hi' fun i => hs _ (hv i)

end Levels

end ComplexGap

end Directions.Critical
