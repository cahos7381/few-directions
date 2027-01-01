/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Incidence.MIMinimum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Label IntermediateField Shape Toric.Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid (d+1))} {u x y τ : ℂ}
variable {q : Fin d → ℂ} {L U : Finset ℂ}
variable {d' f' : ℕ} {q' : Fin d' → ℂ} {B' : Finset (Grid (d'+1))} {u' : ℂ}

namespace Incidence

structure Axes (u : ℂ) (q : Fin d → ℂ) : Prop where
  base_ne : u≠0
  infinite : Infinite u
  algebraic : IsAlgebraic ℚ u
  independent : AlgebraicIndependent ℚ⟮u⟯ q

theorem Axes.complete (h : Axes u q) (hf : 0<f) (hs : standard (d+1) ⊆ B) :
    Coordinates (phases f * B.image (mono (Fin.cons u q))) u q f B := by
  refine ⟨?_,h.independent,h.infinite,h.base_ne,h.algebraic,?_,hf,?_,
    hs Toric.Spike.zero,Toric.Volume.std_generates hs,?_,?_⟩
  · intro x hx
    obtain ⟨τ,hτ,y,hy,rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    apply mul_ne_zero (phase_ne hf hτ)
    apply prod_ne_zero_iff.mpr
    intro i _
    apply zpow_ne_zero
    cases i using Fin.cases with
    | zero => simpa using h.base_ne
    | succ i => simpa using (h.independent.transcendental i).ne_zero
  · intro i
    exact Toric.Basis.gen (Toric.Volume.pure_in hf (mem_image.mpr ⟨_,hs (step i),mono_at_unit _ i⟩))
  · intro x hx
    apply Toric.Basis.gen
    exact Finset.mem_mul.mpr ⟨_,(phase_iff hf).mpr hx,1,
      mem_image.mpr ⟨_,hs Toric.Spike.zero,Toric.Basis.mono_zero _⟩,mul_one _⟩
  · intro x hx
    obtain ⟨τ,hτ,y,hy,rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact ⟨_,ha,τ,(phase_iff hf).mp hτ,rfl⟩
  intro a ha
  exact ⟨_,Toric.Volume.pure_in hf (mem_image_of_mem _ ha),1,one_pow _,(one_mul _).symm⟩

def Filled (u : ℂ) (q : Fin d → ℂ) (f : ℕ) (B : Finset (Grid (d+1))) (n : ℕ)
    (keep : Prop) : Prop :=
  ∃ L : Finset ℂ, (keep → 1∈L) ∧ u∈L ∧ (∀ i,q i∈L) ∧ Coordinates L u q f B ∧ L.card=n

variable {keep : Prop}

theorem fill (h : Axes u q) (hf : 0<f) (hs : standard (d+1) ⊆ B) (hn : n≤f*B.card)
    (hsmall : U.card≤n) (h₁ : keep → 1∈U)
    (ha : ∀ i : Fin (d+1),(Fin.cons u q : Fin (d+1) → ℂ) i∈U)
    (hin : U⊆phases f * B.image (mono (Fin.cons u q)))
    (hcov : ∀ b∈B, ∃ x∈U, ∃ t : ℂ, t^f=1 ∧ x=t*mono (Fin.cons u q) b)
    (hph : ∀ L : Finset ℂ, U⊆L → (∀ i : Fin (d+1),
      (Fin.cons u q : Fin (d+1) → ℂ) i∈generated L) → ∀ x : ℂ,x^f=1 → x∈generated L) :
    Filled u q f B n keep := by
  have ht := h.complete hf hs
  obtain ⟨L,hu,hl,hc⟩ := exists_subsuperset_card_eq hin hsmall
    (by rw [ht.phase_product_card hf];exact hn)
  have hv (i : Fin (d+1)) : (Fin.cons u q : Fin (d+1) → ℂ) i ∈ generated L :=
    Toric.Basis.gen (hu (ha i))
  have hall (x : ℂ) (hx : x∈L) :
      ∃ b∈B, ∃ t : ℂ, t^f=1 ∧ x=t*mono (Fin.cons u q) b := by
    obtain ⟨τ,hτ,y,hy,rfl⟩ := Finset.mem_mul.mp (hl hx)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact ⟨b,hb,τ,(phase_iff hf).mp hτ,rfl⟩
  refine ⟨L,fun hk => hu (h₁ hk),by simpa using hu (ha 0),
    fun i => by simpa using hu (ha i.succ),
    ⟨?_,h.independent,h.infinite,h.base_ne,h.algebraic,hv,hf,hph L hu hv,ht.origin,
      ht.generate,hall,?_⟩,hc⟩
  · intro x hx
    obtain ⟨b,_,t,ht',rfl⟩ := hall _ hx
    exact mul_ne_zero (phase_ne hf ((phase_iff hf).mpr ht')) (ht.mono_nonzero b)
  intro b hb
  obtain ⟨x,hx,t,ht',he⟩ := hcov b hb
  exact ⟨x,hu hx,t,ht',he⟩

end Incidence

end Mixed

end ComplexGap


end Directions.Critical
