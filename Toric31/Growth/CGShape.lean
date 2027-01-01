/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGShapePowers

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Arbitrary finite multiplier sets, in terms of their actual power growth. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

open scoped Pointwise
open Real

variable {d r : ℕ} {κ β ε : ℝ} {S : Finset Chart} {L : Finset ℂ}

def Asymptotic (L : Finset ℂ) (d : ℕ) (κ : ℝ) :=
  Tendsto (fun n : ℕ => (((insert 1 L)^n).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ)

theorem compressed (hd : 1≤d) (hκ : 0<κ) (hg : Asymptotic L d κ)
    (hL : ∀ x∈L,x≠0) (v : Fin r → ℂ)
    (hs : ∀ g∈S,g.1∈insert 1 L)
    (ht : ∀ g∈S,g.2∈Submodule.span ℤ (Words L v))
    (hc : ∀ D : ℕ,∀ q : Fin D → ℂˣ, values q=L → Nonempty (Cover q β))
    (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ X : Finset ℂ, W⊆X ∧ X.card=k ∧
      (((Two.joint S X).card:ℝ)/k)^d*log k/log (log k) ≤ r*β*κ*(d:ℝ)^(d-1)+ε := by
  obtain ⟨q,hq⟩ := listing hL
  obtain ⟨C⟩ := hc _ q hq
  have hA : Allowed S q := fun g h => mem_values.mp (by rw [hq];exact hs g h)
  rw [←hq,words_eq] at ht
  obtain ⟨A⟩ := Wulff.data v ht
  have hG : Growth q d κ := by
    simp only [Growth,size,levels_eq,hq]
    exact hg
  exact upper A C hA hd hκ hG he W

end Shape

open Real
open scoped Pointwise

theorem shape_upper {d r : ℕ} {κ ε : ℝ} {S : Finset Chart} {L : Finset ℂ}
    (hd : 1≤d) (hκ : 0<κ) (hg : Shape.Asymptotic L d κ)
    (hL : ∀ x∈L,x≠0) (v : Fin r → ℂ)
    (hs : ∀ g∈S,g.1∈insert 1 L)
    (ht : ∀ g∈S,g.2∈Submodule.span ℤ (Shape.Words L v))
    (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((((S.biUnion fun g => A.image (act g)) \ A).card:ℝ)/k)^d*log k/log (log k) ≤
        r*κ*(d:ℝ)^(d-1)+ε := by
  simpa only [mul_one,Two.joint,Two.outputs] using Shape.compressed hd hκ hg hL v hs ht
    (fun _ q _ => ⟨Shape.trivial q⟩) he W

end ComplexGap

end Directions.Critical
