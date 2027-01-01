/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVTilt

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

variable {d n m k : ℕ} {B : Finset (Grid d)}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A S T : Finset V} {x y v : V} {f h : V →ₗ[ℚ] ℚ}

theorem cut (ht : Submodule.span ℚ (A : Set V) = ⊤)
    (hv : 0<f v) (hf : ∀ x∈A,f x≤0) :
    ∃ p : V →ₗ[ℚ] ℚ, 0<p v ∧ (∀ x∈A,p x≤0) ∧
      Submodule.span ℚ (↑(insert v (contacts A p)) : Set V) = ⊤ := by
  let Q := A.powerset.filter fun X =>
    ∃ g : V →ₗ[ℚ] ℚ, 0<g v ∧ (∀ x∈A,g x≤0) ∧ contacts A g=X
  have hq (g : V →ₗ[ℚ] ℚ) (hg : 0<g v) (hg' : ∀ x∈A,g x≤0) : contacts A g ∈ Q :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),g,hg,hg',rfl⟩
  obtain ⟨X,hX,hmax⟩ := Q.exists_max_image Finset.card ⟨_,hq f hv hf⟩
  obtain ⟨p,hp,hp',rfl⟩ := (mem_filter.mp hX).2
  refine ⟨p,hp,hp',?_⟩
  by_contra hn
  obtain ⟨g,hg,hg',he⟩ := tilt ht hp hp' hn
  exact (card_lt_card he).not_ge (hmax _ (hq g hg hg'))

end Toric.Volume

end ComplexGap


end Directions.Critical
