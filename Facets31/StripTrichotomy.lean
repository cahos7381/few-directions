/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripLarge
public import Facets31.Cyclic.StripExamples
public import Facets31.Orders.ExampleCartesian

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

/-! At the double logarithm scale there are no nonintegral finite
limits and there is no oscillation, even when the marking varies. -/

open Real Fibres GrowthTypes
variable {d k : ℕ} {b : Bool} {T : Finset Point}

theorem trichotomy (he : ∀ z∈T, z.2≠0) :
    ((¬Admissible T ∨ Law T 1 false) ∧ Coefficient T 0) ∨
    (Admissible T ∧ Law T 1 true ∧ ∃! D : ℕ, 1≤D ∧ Coefficient T D) ∨
    (Admissible T ∧ (∃ d b, 2≤d ∧ Law T d b) ∧ ∀ mark : ℕ → Bool,
      Tendsto (normalized T mark) atTop atTop) := by
  by_cases h : Admissible T
  · obtain ⟨⟨d,b⟩,hl,_⟩ := unique_order h
    change Law T d b at hl
    have := hl.positive
    by_cases hd : 2≤d
    · exact Or.inr (Or.inr ⟨h,⟨d,b,hd,hl⟩,larger hl hd⟩)
    obtain rfl : d=1 := by omega
    cases b
    · exact Or.inl ⟨Or.inr hl,algebraic_scale hl⟩
    exact Or.inr (Or.inl ⟨h,hl,quantized h hl⟩)
  exact Or.inl ⟨Or.inl h,nonactive he h⟩

theorem limits (he : ∀ z∈T, z.2≠0) :
    (∃! D, Coefficient T D) ∨ ∀ mark, Tendsto (normalized T mark) atTop atTop := by
  have uniq (n : ℕ) (h : Coefficient T n) : ∃! D, Coefficient T D :=
    ⟨n,h,fun _ hh => hh.unique h⟩
  rcases trichotomy he with ⟨_,h⟩|⟨_,_,n,⟨_,h⟩,_⟩|⟨_,_,h⟩
  · exact Or.inl (uniq _ h)
  · exact Or.inl (uniq _ h)
  exact Or.inr h

theorem rigidity (he : ∀ z∈T, z.2≠0) {a : ℝ} (ha : 0<a) {f : ℕ → ℕ}
    (hf : Tendsto f atTop atTop) {mark : ℕ → Bool}
    (hl : Tendsto (normalized T mark ∘ f) atTop (nhds a)) :
    Admissible T ∧ Law T 1 true ∧ ∃ D : ℕ, 1≤D ∧ a = D ∧ Coefficient T D := by
  rcases trichotomy he with ⟨_,h⟩|⟨ht,hr,n,⟨hn,h⟩,_⟩|⟨_,_,h⟩
  · have h₀ := tendsto_nhds_unique hl ((h mark).comp hf)
    rw [Nat.cast_zero] at h₀
    exact (ha.ne h₀.symm).elim
  · exact ⟨ht,hr,n,hn,tendsto_nhds_unique hl ((h mark).comp hf),h⟩
  obtain ⟨k,hk,hk'⟩ := ((hl.eventually (gt_mem_nhds (show a<a+1 by linarith))).and
    (((h mark).comp hf).eventually (eventually_ge_atTop (a+1)))).exists
  exact (hk.not_ge hk').elim


end Strip

end Levels

end ComplexGap

end Directions.Critical
