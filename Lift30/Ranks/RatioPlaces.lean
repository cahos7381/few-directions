/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RatioClock
public import Lift30.Local.LocalRigidity

/-!
# Resolving the local alternatives on the intrinsic ratio field
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap MeasureTheory
open _root_.Lift30 (ratioField ClockCover ClockRigidity)

variable {g : Grid ℤ} {v u τ : ℤ → ℝ}

/-- The escaped local scale has a nonzero law tied to the pair of horizontal marks. -/
def ScaleLaw {E : Type} [MetricSpace E] [MeasurableSpace E] (μ : Measure (ℝ × E)) : Prop :=
  AtomlessAxis μ ∧ (∀ y : E, ∀ᵐ q ∂μ, q.2 ≠ y) ∧
  ∃ (W : Type) (_ : MeasurableSpace W) (N : W → ℝ) (D : E → E → W → W)
    (L : ℝ → Measure W) (M : ℝ → ℝ → Measure W), PairIdentity μ N D L M

theorem impossible_ultra {E : Type} [MetricSpace E] [MeasurableSpace E] [ProperSpace E]
    [MeasurableEq E] {μ : Measure (ℝ × E)} [IsProbabilityMeasure μ]
    (h : ScaleLaw μ) (hu : ∀ x y z : E, dist x z ≤ max (dist x y) (dist y z)) : False := by
  obtain ⟨hx,hy,W,inst,N,D,L,M,h⟩ := h
  exact h.not_ultrametric hx hy hu

variable {K : Type} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℝ}
  {Q : ℤ → K × K} {C : Chart} {b : ℂ} {x y : Active g → K}

def EscapeAtInfinity (g : Grid ℤ) (v : ℤ → ℝ) (x y : Active g → K) (φ : K →ₐ[ℚ] ℂ) : Prop :=
  ∃ (μ : Measure (ℝ × ℂ)) (_ : IsProbabilityMeasure μ)
      (d : Active g → ℂ) (Y Z : ℤ → ℂ),
    ScaleLaw μ ∧ (∀ i, (v i,Y i) ∈ fullPoints μ) ∧ ProjectiveClock φ.toRingHom x y d ∧
    ∀ i l j, meets g i l j → Z i-Z l = (Y i-Y l)*d j

def ArchAlternatives (g : Grid ℤ) (v : ℤ → ℝ) (x y : Active g → K)
    (Q : ℤ → K × K) (σ : K →ₐ[ℚ] ℝ) : Prop :=
  ∀ φ ∈ others σ, (∃ μ : ProbabilityMeasure (ℂ × ℂ),
    Tendsto (rankLaw (fun i => (φ (Q i).1,φ (Q i).2))) atTop (nhds μ)) ∨
      EscapeAtInfinity g v x y φ

theorem RankInput.arch (h : RankInput g v u τ) (hr : ClockRigidity v (time g τ) (meets g))
    (hq : Represents σ Q v u C b) (hd : Axis g Q x y)
    (hgen : Subfield.closure (clockValues (clockRatio x y)) = ⊤)
    (ha : ArchAlternatives g v x y Q σ) : ArchLimits Q σ := by
  intro φ hφ
  rcases ha φ hφ with ht | ⟨μ,hm,d,Y,Z,⟨hx,hy,W,inst,N,D,L,M,hid⟩,hs,hc,hZ⟩
  · exact ht
  obtain ⟨i,j,l,r,s,m,hr',hs',hm',hv,hrs,hrm⟩ := h.triangle
  have hu (i j : ℤ) (k : Active g) (he : meets g i j k) :
      u i-u j = (v i-v j)*time g τ k := (h.contact i j k he).trans (mul_comm ..)
  have he := hid.fixed_complex hx hy hs hc (hq.projective h hd) hgen hr hu hZ
    hr' hs' hm' hv hrs hrm
  apply False.elim
  apply (mem_erase.mp hφ).1
  ext z
  exact DFunLike.congr_fun he z

end Directions.BandGap.Lift.Tail
