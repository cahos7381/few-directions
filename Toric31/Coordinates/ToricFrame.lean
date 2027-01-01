/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricMoves

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
variable {L : Finset ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}


open Fibres Levels
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {k r : ℕ} {v : Fin r → ℂ} {κ a : ℝ}

open IntermediateField Label.General
variable {τ ζ x : ℂ}

theorem frames (h : Base T p z) (hc : Coordinates (ratios T p) q f B) :
    ∃ C M : ℕ, ∃ u : Fin (rank T p z*f.totient) → ℂ,
      ∀ A : Finset ℂ, 2≤A.card → Nonempty (Twisted B q u A C M (excess A T)) := by
  obtain ⟨v,hv,_,hi⟩ := selection T p z
  let ζ := Complex.exp (2*Real.pi*Complex.I / f)
  have hz : IsPrimitiveRoot ζ f := Complex.isPrimitiveRoot_exp f hc.pos.ne'
  obtain ⟨C,hC⟩ := lifted_moves h hc hv hz
  obtain ⟨M,hM⟩ := coordinates_moves h hc
  have hh (b : B) : ∃ w∈T, ∃ τ : ℂ, τ^f=1 ∧ p.2/w.2=τ*mono q b.val := by
    obtain ⟨x,hx,τ,ht,he⟩ := hc.realized b.val b.property
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact ⟨w,hw,τ,ht,he⟩
  choose w hw τ ht he using hh
  refine ⟨C,M,lifted v f ζ,fun A ha => ⟨⟨hc.independent,hc.linear hi hz,hC A ha,
    fun i => ⟨1,stable_one _,by simpa only [one_mul] using hM A ha i⟩,
    Inactive.images A T p,target h ha,fun b => (chart p (w b)).2,τ,
    fun b => stable _ hc.pos hz (ht b),?_⟩⟩⟩
  intro b y hy
  refine mem_biUnion.mpr ⟨_,mem_image_of_mem (chart p) (hw b),?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨_,hx,by simp [act,chart,he]⟩


end Toric

end ComplexGap

end Directions.Critical
