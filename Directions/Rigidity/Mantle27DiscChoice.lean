module

public import Directions.Rigidity.Mantle27DiscProbability

/-!
# A maximizing probability for the common lower bound of all regularizations
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

def LowerEnergy (ν : Measure ℂ) (e : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → e ≤ energy r ν ν

structure Optimum (K : Set ℂ) (ν : Measure ℂ) (e : ℝ) : Prop where
  compact : IsCompact K
  carried : ∀ᵐ w ∂ν, w ∈ K
  lower : LowerEnergy ν e
  best : ∀ (ρ : Measure ℂ) [IsProbabilityMeasure ρ], (∀ᵐ w ∂ρ, w ∈ K) →
    ∀ d : ℝ, LowerEnergy ρ d → d ≤ e

omit [IsFiniteMeasure ν] in
theorem Optimum.bounded (h : Optimum K ν e) : BoundedMass ν :=
  BoundedMass.of_compact h.compact h.carried

omit [IsFiniteMeasure ρ] in
theorem optimum_exists [IsProbabilityMeasure ρ] (hk : IsCompact K)
    (hs : ∀ᵐ z ∂ρ, z ∈ K) (hρ : LowerEnergy ρ c) :
    ∃ (ν : Measure ℂ) (e : ℝ), IsProbabilityMeasure ν ∧ Optimum K ν e := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let S := {m : ℝ | ∃ p : ProbabilityMeasure ↥K, LowerEnergy (plane p) m}
  let e := sSup S
  obtain ⟨p,hp⟩ := exists_plane hk.measurableSet hs
  have h₀ : S.Nonempty := ⟨c,p,hp.symm ▸ hρ⟩
  have hu : (univ : Set (ProbabilityMeasure ↥K)).Nonempty := ⟨p,mem_univ _⟩
  have hm (r : ℝ) (hr : 0 < r) : ∃ q : ProbabilityMeasure ↥K,
      ∀ y ∈ S, y ≤ energy r (plane q) (plane q) := by
    obtain ⟨q,_,he⟩ := isCompact_univ.exists_isMaxOn hu (energy_continuous hk hr).continuousOn
    refine ⟨q,?_⟩
    rintro y ⟨s,hs'⟩
    exact (hs' r hr).trans (he (mem_univ s))
  let T := fun r : ↥(Ioi (0:ℝ)) =>
    {q : ProbabilityMeasure ↥K | e ≤ energy r.val (plane q) (plane q)}
  have ht (r) : IsClosed (T r) :=
    isClosed_le continuous_const (energy_continuous hk r.property)
  have hd : Directed (· ⊇ ·) T := by
    intro r t
    have hf {s u : ↥(Ioi (0:ℝ))} (h : s.val ≤ u.val) : T s ⊆ T u := by
      intro p hh
      have hb := BoundedMass.of_compact hk (plane_carried hk.measurableSet p)
      exact hh.trans (energy_mono hb hb s.property h)
    rcases le_total r.val t.val with h|h
    · exact ⟨r,Subset.rfl,hf h⟩
    exact ⟨t,hf h,Subset.rfl⟩
  have hn (r) : (T r).Nonempty := by
    obtain ⟨q,hq⟩ := hm _ r.property
    exact ⟨q,csSup_le h₀ hq⟩
  obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd hn (fun r => (ht r).isCompact) ht
  refine ⟨plane q,e,inferInstance,hk,plane_carried hk.measurableSet q,
    (fun r hr => mem_iInter.mp hq ⟨r,hr⟩),?_⟩
  intro η _ hη d hd'
  obtain ⟨u,hu'⟩ := exists_plane hk.measurableSet hη
  obtain ⟨v,hv⟩ := hm 1 zero_lt_one
  exact le_csSup ⟨_,hv⟩ (show d ∈ S from ⟨u,hu'.symm ▸ hd'⟩)

end Disc

end Directions.Mantle
