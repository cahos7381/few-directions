/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVPhaseBound

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Shape Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid d)} {i : Fin d}
variable {q p : Fin d → ℂ} {x y τ : ℂ} {L U : Finset ℂ}

def Filled (q : Fin d → ℂ) (f : ℕ) (B : Finset (Grid d)) (n : ℕ) : Prop :=
  ∃ L : Finset ℂ, 1∈L ∧ (∀ i, q i∈L) ∧ Coordinates L q f B ∧ L.card=n

structure Seed (q : Fin d → ℂ) (f : ℕ) (B : Finset (Grid d)) (n : ℕ) where
  val : Finset ℂ
  small : val.card ≤ n
  has : (standard d).image (mono q) ⊆ val
  inside : val ⊆ phases f * B.image (mono q)
  covers : ∀ b∈B, ∃ x∈val, ∃ t : ℂ, t^f=1 ∧ x=t*mono q b
  phase : ∀ L : Finset ℂ, val ⊆ L → (∀ i,q i∈generated L) →
    ∀ x : ℂ,x^f=1 → x∈generated L

theorem Seed.fill (S : Seed q f B n) (hi : AlgebraicIndependent ℚ q) (hf : 0<f)
    (hs : standard d ⊆ B) (hn : n≤f*B.card) : Filled q f B n := by
  obtain ⟨L,hu,hl,hc⟩ := exists_subsuperset_card_eq S.inside S.small
    (by rw [phase_product_card hi hf]; exact hn)
  have hb := S.has.trans hu
  have h₁ : 1∈L := hb (mem_image.mpr ⟨0,Spike.zero,Basis.mono_zero _⟩)
  have hq (i : Fin d) : q i∈L :=
    hb (mem_image.mpr ⟨unit i,step i,Basis.mono_unit hi i⟩)
  have hg (i : Fin d) : q i ∈ generated L := Basis.gen (hq i)
  have hall (x : ℂ) (hx : x∈L) :
      ∃ b∈B, ∃ t : ℂ, t^f=1 ∧ x=t*mono q b := by
    obtain ⟨τ,hτ,y,hy,rfl⟩ := Finset.mem_mul.mp (hl hx)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact ⟨b,hb,τ,(phase_iff hf).mp hτ,rfl⟩
  refine ⟨L,h₁,hq,⟨?_,hi,hg,hf,S.phase L hu hg,hs Spike.zero,std_generates hs,hall,?_⟩,hc⟩
  · intro x hx
    obtain ⟨b,_,t,ht,rfl⟩ := hall _ hx
    exact mul_ne_zero (phase_ne hf ((phase_iff hf).mpr ht)) (mono_nonzero hi b)
  intro b hb
  obtain ⟨x,hx,t,ht,he⟩ := S.covers b hb
  exact ⟨x,hu hx,t,ht,he⟩

theorem pure_in (hf : 0<f) : B.image (mono q) ⊆ phases f * B.image (mono q) := by
  intro x hx
  exact Finset.mem_mul.mpr ⟨1,one_phase hf,x,hx,one_mul _⟩

end Toric.Volume

end ComplexGap


end Directions.Critical
