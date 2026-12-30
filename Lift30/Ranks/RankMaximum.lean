/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankRecurring

/-!
# An active stationary rank process almost surely has a largest clock scale
-/

@[expose] public section
open Filter Function MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.Rank

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T X : Ω → Ω} {S : Ω → Scale} {V : Ω → ℝ} {A : Set Ω}

theorem Scale.Observable.noMaximum (h : Scale.Observable S) :
    MeasurableSet {ω | (S ω).NoMaximum} := by
  unfold Scale.NoMaximum
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j => (h j k).compl

theorem Scale.Next.noMaximum {s s' : Scale} (h : s.Next s') (hn : s.NoMaximum) :
    s'.NoMaximum := by
  intro j
  obtain ⟨i,hi⟩ := hn (j+1)
  exact ⟨i-1,by simpa only [h _ _,sub_add_cancel] using hi⟩

theorem maximum_ae (ht : MeasurePreserving T μ μ) (hx : MeasurePreserving X μ μ)
    (hA : MeasurableSet A) (hs : Scale.Observable S) (hv : Measurable V)
    (hn : ∀ᵐ ω ∂μ, ω ∈ A → T ω ∈ A ∧ (S ω).Next (S (T ω)))
    (hd : ∀ᵐ ω ∂μ, ω ∈ A → ∃ (d : Diagram) (v : ℤ → ℝ),
      d.Proper ∧ d.Triangles (S ω) ∧ d.Drifts v ∧ Injective v ∧
        ∀ n : ℕ, v n = V (X^[n] ω)) :
    ∀ᵐ ω ∂μ, ω ∈ A → ∃ h : ℤ, ∀ e : ℤ, (S ω).le e h := by
  let U := A ∩ {ω | (S ω).NoMaximum}
  have hs' : ∀ᵐ ω ∂μ, ω ∈ U → T ω ∈ U ∧ (S ω).Next (S (T ω)) := by
    filter_upwards [hn] with ω hw hu
    obtain ⟨ha,hnext⟩ := hw hu.1
    exact ⟨⟨ha,hnext.noMaximum hu.2⟩,hnext⟩
  have hu : μ U = 0 := by
    apply no_bounded_scales ht (hA.inter hs.noMaximum) hs hs'
    filter_upwards [hd,recurrent_drifts hx hv] with ω hw hr hu
    obtain ⟨d,v,hp,htri,hdr,hi,he⟩ := hw hu.1
    exact ⟨htri.no_rays hdr hp ((hr v he).interleaved hi) hu.2,
      d,v,htri,hdr,hi.ne (by decide)⟩
  rw [ae_iff]
  apply measure_mono_null _ hu
  intro ω hω
  change ¬(ω ∈ A → ∃ h : ℤ, ∀ e : ℤ, (S ω).le e h) at hω
  push Not at hω
  exact hω

end Directions.BandGap.Lift.Rank
