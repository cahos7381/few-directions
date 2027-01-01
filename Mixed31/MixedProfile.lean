/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Phases.MixedPhaseFrame
public import Mixed31.MixPhaseField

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


open Toric (ratios rank generated_height)

theorem upper_profile (h : Base T p z) (hc : Coordinates (ratios T p) u q f B)
    (hs : ∀ τ : ℂ, τ^f=1 →
      τ ∈ Submodule.span ℚ⟮u⟯ (Set.range (fun i : Fin s => ζ^i.val)))
    (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1)) atTop (𝓝 κ))
    (ha : leading (d+1) (rank T p z*s) u κ < a) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      score (d+1) k (excess A T) < a := by
  refine decode_upper h ?_ W ha
  intro y hy V
  obtain ⟨v,hv⟩ := Toric.coefficients hc.nonzero z
  have ha' : ∀ g∈Levels.family T p z,g.1∈insert 1 (ratios T p) := by
    intro g h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact mem_insert_of_mem (mem_image_of_mem (fun w : Point => p.2/w.2) hw)
  have hb : ∀ i : Fin (rank T p z),∀ τ∈Shape.phases f,
      τ*v i ∈ Submodule.span ℚ⟮u⟯ (Set.range (core v ζ s)) :=
    fun i τ ht => core_span v i (hs τ ((Shape.phase_iff hc.pos).mp ht))
  rw [leading,←LocalSize.measure_identity,Nat.cast_add,Nat.cast_one,mul_right_comm] at hy
  filter_upwards [hc.columns_upper hg (Height.primitive_nonzero _)
    (Height.primitive_root hc.algebraic) v (core v ζ s) hb ha' hv hy V.card] with k hk
  exact hk V le_rfl

/-- The exact leading term for a finite phase group, one algebraic axis
and any number of independent transcendental axes. -/
theorem profile (h : Base T p z) (hc : Coordinates (ratios T p) u q f B)
    (hz : IsPrimitiveRoot ζ f)
    (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1)) atTop (𝓝 κ))
    (mark : ℕ → Bool) :
    Tendsto (fun k => score (d+1) k (leastExcess T k (mark k))) atTop
      (𝓝 (leading (d+1) (rank T p z * degree u ζ) u κ)) := by
  obtain ⟨μ,hμ,ht,_⟩ := hc.growth
  have hκ : 0<κ := hμ.trans_eq (tendsto_nhds_unique ht hg)
  have hl : LinearIndependent (over u q) (fun i : Fin (degree u ζ) => ζ^i.val) :=
    phase_independent hc.independent hc.pos hz
  exact geometry_limit T (fun _ ha => lower_profile h hc hz.pow_eq_one hl hκ hg ha)
    (fun _ ha => upper_profile h hc (fun _ ht => phase_span ℚ⟮u⟯ hc.pos hz ht) hg ha _) mark


end Mixed

end ComplexGap

end Directions.Critical
