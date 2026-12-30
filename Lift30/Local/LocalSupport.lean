module

public import Lift30.Local.LocalEuclidean

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Extending a power law from independent pairs to the full support

The horizontal marginal is diffuse. The joint law is otherwise
arbitrary, including singular distributions. The support is expressed
through positive neighbourhoods to minimize import dependencies.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

section Points

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

def fullPoints (μ : Measure X) : Set X := {x | ∀ U ∈ 𝓝 x, 0 < μ U}

theorem ae_fullPoints [HereditarilyLindelofSpace X] (μ : Measure X) :
    ∀ᵐ x ∂μ, x ∈ fullPoints μ := by
  change fullPoints μ ∈ ae μ
  rw [← compl_compl (fullPoints μ)]
  apply (HereditarilyLindelofSpace.isLindelof _).compl_mem_sets_of_nhdsWithin
  intro x hx
  change ¬∀ U ∈ 𝓝 x, 0 < μ U at hx
  push Not at hx
  obtain ⟨U,hU,hu⟩ := hx
  exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,compl_mem_ae_iff.mpr (nonpos_iff_eq_zero.mp hu)⟩

theorem prod_fullPoints [SFinite μ] {x y : X} (hx : x ∈ fullPoints μ)
    (hy : y ∈ fullPoints μ) : (x,y) ∈ fullPoints (μ.prod μ) := by
  intro U hU
  rw [nhds_prod_eq] at hU
  obtain ⟨S,hS,T,hT,hsub⟩ := mem_prod_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (hx _ hS).ne' (hy _ hT).ne'

theorem fullPoints_exists {x : X} {U : Set X} {P : X → Prop}
    (hx : x ∈ fullPoints μ) (hU : U ∈ 𝓝 x) (hP : ∀ᵐ y ∂μ, P y) :
    ∃ y ∈ U, P y := by
  by_contra! hn
  exact (hx U hU).ne' (measure_mono_null (fun y hy => hn y hy) (ae_iff.mp hP))

end Points

section Distances

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
variable {μ : Measure (ℝ × E)} {c p : ℝ}

def AtomlessAxis (μ : Measure (ℝ × E)) : Prop := ∀ r : ℝ, ∀ᵐ x ∂μ, x.1 ≠ r

def PairPower (μ : Measure (ℝ × E)) (c p : ℝ) : Prop :=
  ∀ᵐ z ∂(μ.prod μ), z.1.1 ≠ z.2.1 →
    dist z.1.2 z.2.2 = c * dist z.1.1 z.2.1 ^ p

theorem PairPower.full [SFinite μ] (h : PairPower μ c p) :
    DistancePower (fun x : fullPoints μ => x.val.1) (fun x => x.val.2) c p := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ hne
  change x.1 ≠ y.1 at hne
  let S := (ℝ × E) × (ℝ × E)
  let f (q : S) := dist q.1.1 q.2.1
  let g (q : S) := dist q.1.2 q.2.2
  have hf : ContinuousAt f (x,y) := (continuous_fst.fst.dist continuous_snd.fst).continuousAt
  have hg : ContinuousAt g (x,y) := (continuous_fst.snd.dist continuous_snd.snd).continuousAt
  have hf₀ : f (x,y) ≠ 0 := (dist_pos.mpr hne).ne'
  have hh : ContinuousAt (fun z => g z - c*f z^p) (x,y) :=
    hg.sub (continuousAt_const.mul (hf.rpow_const (Or.inl hf₀)))
  by_contra hneq
  have hn := hh.eventually_ne (sub_ne_zero.mpr hneq)
  obtain ⟨z,⟨h₁,h₂⟩,hz⟩ := fullPoints_exists (prod_fullPoints hx hy)
    (U := {z | g z - c*f z^p ≠ 0 ∧ f z ≠ 0}) (hn.and (hf.eventually_ne hf₀)) h
  exact h₁ (sub_eq_zero.mpr (hz (dist_ne_zero.mp h₂)))

theorem AtomlessAxis.compact [ProperSpace E] [IsProbabilityMeasure μ] (h : AtomlessAxis μ) :
    CompactTrack (fun x : fullPoints μ => x.val.1) (fun x => x.val.2) := by
  obtain ⟨x,hx⟩ := (ae_fullPoints μ).exists
  apply compact_track_of_infinite (isCompact_closedBall x 1)
  intro hfin
  have hh := (eventually_all_finite hfin (l := ae μ) (p := fun r q => q.1 ≠ r)).mpr
    (fun r _ => h r)
  obtain ⟨y,hy,hy',hne⟩ := fullPoints_exists hx (Metric.closedBall_mem_nhds x zero_lt_one)
    ((ae_fullPoints μ).and hh)
  exact hne y.1 ⟨⟨y,hy'⟩,hy,rfl⟩ rfl

theorem no_ultrametric_pairs [ProperSpace E] [IsProbabilityMeasure μ] (h : PairPower μ c p)
    (hc : 0 < c) (ha : AtomlessAxis μ) (hu : ∀ a b d : E, dist a d ≤ max (dist a b) (dist b d)) :
    False :=
  no_ultrametric_power h.full hc ha.compact hu

end Distances

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] {μ : Measure (ℝ × E)} [IsProbabilityMeasure μ]
    {c p : ℝ}

theorem PairPower.affine (h : PairPower μ c p) (hc : 0 < c) (ha : AtomlessAxis μ) :
    p = 1 ∧ ∃ A B : E, A ≠ 0 ∧ ∀ z ∈ fullPoints μ, z.2 = z.1 • A + B := by
  obtain ⟨hp,A,B,hA,hY⟩ := h.full.affine hc ha.compact
  exact ⟨hp,A,B,hA,fun z hz => hY ⟨z,hz⟩⟩

end Euclidean

end Directions.BandGap.Lift
