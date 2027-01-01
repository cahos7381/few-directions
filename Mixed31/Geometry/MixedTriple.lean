/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedAlgGeometry
public import Toric31.Coordinates.ToricOne
public import Facets31.Real.CGRealEnd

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

open Examples

def triple (u x : ℂ) := template {u,x} 1

theorem triple_config (hu : u ≠ 0) (ht : Transcendental ℚ x) :
    Configuration (triple u x) (Examples.row 0) (foot x) u (fun _ : Fin 1 => x) := by
  have hx : x≠0 := ht.ne_zero
  let U := ({u,x} : Finset ℂ)
  let q : Fin 1 → ℂ := fun _ => x
  have huq : ∀ i,axes u q i ∈ U := by
    intro i
    cases i using Fin.cases with
    | zero => simp [axes,U]
    | succ j => simp [axes,q,U]
  have hx' : x∈U := by simp [U]
  refine ⟨⟨?_,Examples.mem_row U (by decide : 0<1),mem_foot hx' 1,?_⟩,fun i => realizes (huq i) 1,?_⟩
  · intro w hw
    rcases mem_union.mp hw with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      have : y≠0 := by
        rcases mem_insert.mp hy with rfl|hy
        · exact hu
        rwa [mem_singleton.mp hy]
      exact inv_ne_zero this
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact one_ne_zero
  · exact fun he => (trans_infinite ht).ne_one (inv_eq_one.mp he.symm)
  intro w hw
  refine (Examples.ratios _ _ _ hw).imp_right ?_
  intro hy
  have hc : (Examples.row 0).2/w.2∈Set.range (axes u q) := by
    rw [axes_range]
    rcases mem_insert.mp hy with he|he
    · exact Or.inl he
    exact Or.inr ⟨0,(mem_singleton.mp he).symm⟩
  obtain ⟨i,hi⟩ := hc
  exact ⟨i,hi.symm⟩

theorem triple_rank (hu : u ≠ 0) (hi : IsAlgebraic ℚ u) (ht : Transcendental ℚ x) :
    Toric.rank (triple u x) (Examples.row 0) (foot x) = 1 := by
  have h := triple_config hu ht
  apply Toric.row_rank h.toBase
  intro hf
  have he := hf _ h.first _ h.second _ (mem_foot (mem_insert_self u {x}) 1)
  simp only [Examples.row,foot,determinant,Nat.cast_zero] at he
  have hh : u⁻¹ = x⁻¹ := by linear_combination -he
  exact ht ((inv_inj.mp hh) ▸ hi)


end Mixed

end ComplexGap

end Directions.Critical
