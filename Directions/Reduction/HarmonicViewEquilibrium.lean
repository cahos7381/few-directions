module

public import Directions.Reduction.HarmonicViewVisibility

/-!
# Rigidity of the cubic envelope at its central observer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace HarmonicView

open MeasureTheory Filter
open scoped Classical Topology
variable {μ ν : Measure ℂ} {v w x y z : ℂ} {r M : ℝ} {n m : ℕ}
open Frost BandGap Fekete
variable {ι : Type*} {L : Filter ι} [L.NeBot] {Q A : ι → Finset ℂ}
  {C α B : ℝ} {Λ : Measure ℂ} {p q : ℂ}

open Bearing

def CeilingAt (μ Λ : Measure ℂ) (p : ℂ) : Prop :=
  ∀ v : ℂ, v.im≠0 → ∀ q ∈ live μ, cubicField μ Λ v q ≤ -3*U μ I p

variable [IsProbabilityMeasure μ]

theorem sight_equal (h : Cloud L Q A μ C α B)
    (hl : Λ = ENNReal.ofReal (3/2) • visible μ p)
    (hv : v.im≠0) : cubicField μ Λ v p = -3*U μ I p := by
  have he := eye_potential h hv p
  rw [cubicField,hl,Bearing.potential,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num)]
  unfold Bearing.potential at he
  linarith

variable [IsFiniteMeasure Λ]

theorem observer (h : Cloud L Q A μ C α B) (hr : OnRing Λ) (hm : Λ.real Set.univ=3/2)
    (hp : p ∈ live μ) (hc : CeilingAt μ Λ p) :
    Λ = ENNReal.ofReal (3/2) • visible μ p := by
  have := visible_probability (μ:=μ) p
  refine three_halves (eye_ring h p) hr hm fun v hv => ?_
  rw [eye_potential h hv p]
  have ht := hc v hv p hp
  unfold cubicField at ht
  linarith

theorem observer_min (h : Cloud L Q A μ C α B) (hr : OnRing Λ) (hm : Λ.real Set.univ=3/2)
    (hp : p ∈ live μ) (hc : CeilingAt μ Λ p) (hv : v.im≠0) :
    IsMinOn (U μ v) (live μ) p := by
  have he := sight_equal h (observer h hr hm hp hc) hv
  intro q hq
  have ht := hc v hv q hq
  unfold cubicField at he ht
  change U μ v p ≤ U μ v q
  linarith

omit [IsFiniteMeasure Λ] in
theorem pick_observer (h : Cloud L Q A μ C α B) (hr : OnRing Λ)
    (hc : ∀ v : ℂ, v.im≠0 → ∀ q ∈ live μ,
      ∃ y ∈ live μ, cubicField μ Λ v q ≤ cubicField μ Λ I y) :
    ∃ p ∈ live μ, CeilingAt μ Λ p := by
  obtain ⟨p,hp,hmin⟩ := (live_disk h).exists_isMinOn (live_nonempty
    (MeasureTheory.IsProbabilityMeasure.ne_zero μ))
    (h.continuous_at_view (v:=I) (by simp)).continuousOn
  refine ⟨p,hp,fun v hv q hq => ?_⟩
  obtain ⟨y,hy,ht⟩ := hc v hv q hq
  refine ht.trans ?_
  rw [cubicField,view_origin hr]
  linarith [show U μ I p ≤ U μ I y from hmin hy]

end HarmonicView

end Directions
