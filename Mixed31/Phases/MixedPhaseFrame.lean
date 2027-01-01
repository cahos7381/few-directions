/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Phases.MixedRotations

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

theorem phase_frames (h : Base T p z) (hc : Coordinates (ratios T p) u q f B)
    (hz : ζ^f=1) (hs : LinearIndependent (over u q) (fun i : Fin s => ζ^i.val)) :
    ∃ C M : ℕ, ∃ v : Fin (rank T p z) → ℂ,
      ∀ A : Finset ℂ, 2≤A.card → Nonempty (Neigh.PhaseFrame B ℚ⟮u⟯ u q
        (rotate (core v ζ s) f) A C M (excess A T)) := by
  obtain ⟨v,hv,_,hi⟩ := Toric.selection T p z
  obtain ⟨C,hC⟩ := rotations h hc hv hz s
  obtain ⟨M,hM⟩ := cheap h hc
  have hh (b : B) : ∃ w∈T, ∃ τ : ℂ, τ^f=1 ∧ p.2/w.2=τ*mono (Neigh.factors u q) b.val := by
    obtain ⟨x,hx,τ,ht,he⟩ := hc.realized b.val b.property
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact ⟨w,hw,τ,ht,he⟩
  choose w hw τ ht he using hh
  refine ⟨C,M,v,fun A ha => ⟨⟨hc.independent,
    rotate_linear hc.pos (hc.linear hi hz hs),hC A ha,
    fun i => ⟨1,rotate_phase _ hc.pos (one_pow _),by simpa only [one_mul] using hM A ha i⟩,
    Inactive.images A T p,Toric.target h ha,fun b => (chart p (w b)).2,τ,
    fun b => rotate_phase _ hc.pos (ht b),?_⟩⟩⟩
  intro b y hy
  refine mem_biUnion.mpr ⟨_,mem_image_of_mem (chart p) (hw b),?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨_,hx,by simp [act,chart,he]⟩

theorem lower_profile (h : Base T p z) (hc : Coordinates (ratios T p) u q f B)
    (hz : ζ^f=1) (hs : LinearIndependent (over u q) (fun i : Fin s => ζ^i.val))
    (hκ : 0<κ) (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1)) atTop (𝓝 κ))
    (ha : a < leading (d+1) (rank T p z*s) u κ) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℂ, A.card=k → a < score (d+1) k (excess A T) := by
  have := phase_one hc.pos
  obtain ⟨C,M,v,hv⟩ := phase_frames h hc hz hs
  filter_upwards [eventually_ge_atTop 2,phase_lower _ C M hc.base_ne hc.algebraic
    (mem_adjoin_simple_self ℚ u) hc.origin hc.generate hκ hg ha] with k hk he A hA
  exact he hA (hv A (by omega)).some


end Mixed

end ComplexGap

end Directions.Critical
