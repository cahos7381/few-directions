/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGShapeGroup
public import Toric31.Growth.CGKhovLimit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The totient correction for arbitrary finite multiplier sets. -/

namespace ComplexGap

open Real
open scoped Pointwise Topology

theorem shape_torsion_upper {d r f : ℕ} {κ ε : ℝ} {S : Finset Chart} {L : Finset ℂ}
    (hd : 1≤d) (hκ : 0<κ) (hg : Shape.Asymptotic L d κ)
    (hL : ∀ x∈L,x≠0) (hf : 0<f) (hp : ∀ y : ℂ,y^f=1 → y∈Shape.generated L)
    (v : Fin r → ℂ) (hs : ∀ g∈S,g.1∈insert 1 L)
    (ht : ∀ g∈S,g.2∈Submodule.span ℤ (Shape.Words L v))
    (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((((S.biUnion fun g => A.image (act g)) \ A).card:ℝ)/k)^d*log k/log (log k) ≤
        r*((f.totient:ℝ)/f)*κ*(d:ℝ)^(d-1)+ε := by
  exact Shape.compressed hd hκ hg hL v hs ht (Shape.from_phases hf hL hp) he W

theorem shape_classified {L : Finset ℂ} (hL : ∀ x∈L,x≠0) (hi : ∃ x∈L,Infinite x) :
    ∃ d : ℕ, ∃ κ : ℝ, 1≤d ∧ 0<κ ∧ Shape.Asymptotic L d κ ∧
      ∀ {r f : ℕ} {ε : ℝ} {S : Finset Chart}, 0<f → (∀ y : ℂ,y^f=1 → y∈Shape.generated L) →
      ∀ v : Fin r → ℂ, (∀ g∈S,g.1∈insert 1 L) →
      (∀ g∈S,g.2∈Submodule.span ℤ (Shape.Words L v)) →
      0<ε → ∀ W : Finset ℂ,
      ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
        ((((S.biUnion fun g => A.image (act g)) \ A).card:ℝ)/k)^d*log k/log (log k) ≤
          r*((f.totient:ℝ)/f)*κ*(d:ℝ)^(d-1)+ε := by
  obtain ⟨x,hx,h⟩ := hi
  obtain ⟨d,κ,hd,hκ,hg⟩ := Shape.infinite_growth hx (hL _ hx) h
  exact ⟨d,κ,hd,hκ,hg,fun hf hp v hs ht he W =>
    shape_torsion_upper hd hκ hg hL hf hp v hs ht he W⟩

end ComplexGap

end Directions.Critical
