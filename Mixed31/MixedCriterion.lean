/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Coordinates.MixedAxisUnique

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Coordinate-free hypotheses and invariance of the discrete volume. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

open Shape

def AdmitsAxis (L : Finset ℂ) (d : ℕ) : Prop :=
  ∃ (a : ℂ) (g : Fin d → ℂ),AlgebraicIndependent ℚ g ∧ (∀ i,g i∈generated L) ∧
    a∈generated L ∧ IsAlgebraic ℚ a ∧ a≠0 ∧ Infinite a ∧
    ∀ x∈L,GrowthTypes.Tied (Fin.cons a g) x

theorem Coordinates.admits (h : Coordinates L u q f B) : AdmitsAxis L d := by
  have hq : AlgebraicIndependent ℚ q :=
    h.independent.restrictScalars (algebraMap ℚ ℚ⟮u⟯).injective
  refine ⟨u,q,hq,fun i => by simpa using h.free i.succ,h.axis_mem,h.algebraic,
    h.base_ne,h.infinite,?_⟩
  intro x hx
  obtain ⟨b,_,z,hz,he⟩ := h.cover x hx
  refine ⟨f,h.pos,f • b,?_⟩
  change x^f=mono (Fin.cons u q) (f • b)
  rw [he,mul_pow,hz,one_mul,Toric.Basis.mono_nsmul]

theorem admits_iff (h₁ : 1∈L) (hL : ∀ x∈L,x≠0) :
    AdmitsAxis L d ↔ ∃ (u : ℂ) (q : Fin d → ℂ) (f : ℕ) (B : Finset (Grid (d+1))),
      Coordinates L u q f B := by
  constructor
  · rintro ⟨a,g,hi,hg,ha,halg,ha₀,hai,ht⟩
    exact coordinates h₁ hL hi hg ha halg ha₀ hai ht
  rintro ⟨_,_,_,_,h⟩
  exact h.admits

variable {d' f' : ℕ} {u' : ℂ} {q' : Fin d' → ℂ} {B' : Finset (Grid (d'+1))}

theorem Coordinates.dimension (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B') :
    d=d' := by
  obtain ⟨κ,hκ,_,hg⟩ := h.growth
  obtain ⟨κ',hκ',_,hg'⟩ := h'.growth
  have hf := h.pos
  have hf' := h'.pos
  rcases lt_trichotomy d d' with hl|he|hl
  · have hz := Khovanskii.lower_powers (u:=fun n => ((insert 1 L)^n).card)
      hg (Nat.succ_lt_succ hl)
    exact False.elim ((by positivity : (f':ℝ)*κ'≠0) (tendsto_nhds_unique hg' hz))
  · exact he
  have hz := Khovanskii.lower_powers (u:=fun n => ((insert 1 L)^n).card)
    hg' (Nat.succ_lt_succ hl)
  exact False.elim ((by positivity : (f:ℝ)*κ≠0) (tendsto_nhds_unique hg hz))

theorem Coordinates.sum_card (h : Coordinates L u q f B)
    (h' : Coordinates L u' q' f' B') (n : ℕ) :
    (n • B).card=(n • B').card := by
  apply Nat.eq_of_mul_eq_mul_left h.pos
  rw [←h.saturation_card,h.order_eq h',h'.saturation_card]

theorem Coordinates.volume {κ : ℝ} (h : Coordinates L u q f B)
    (h' : Coordinates L u' q' f' B')
    (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1)) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ => ((n • B').card:ℝ)/(n:ℝ)^(d'+1)) atTop (𝓝 κ) := by
  apply hg.congr
  intro n
  rw [h.sum_card h' n,h.dimension h']

end Mixed

end ComplexGap

end Directions.Critical
