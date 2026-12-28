module

public import Directions.Rigidity.Mantle27PerturbControl

/-!
# From strict subharmonicity to vanishing mass of the small-gradient region
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Wolff


open Complex Metric
variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h δ r t R M C x y : ℝ}

def StrictBoxMass (R M : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧
    ∀ u : ℂ → ℝ, ContDiff ℝ 2 u → (∀ z ∈ Q (R+2), 0 < lap u z) →
      (∀ z ∈ Q (R+2), |dx u z| ≤ M) → (∀ z ∈ Q (R+2), |dy u z| ≤ M) →
      ∀ S : Set ℂ, MeasurableSet S → S ⊆ Q R →
        (∀ z ∈ S, |dx u z| ≤ t) → (∀ z ∈ S, |dy u z| ≤ t) →
        (∫ z in S, lap u z) < δ

def WeakBoxMass (R M : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧
    ∀ u : ℂ → ℝ, ContDiff ℝ 2 u → (∀ z ∈ Q (R+2), 0 ≤ lap u z) →
      (∀ z ∈ Q (R+2), |dx u z| ≤ M) → (∀ z ∈ Q (R+2), |dy u z| ≤ M) →
      (∫ z in Q R ∩ {z | |dx u z| < t ∧ |dy u z| < t}, lap u z) < δ

theorem box_subset_plus_two (R : ℝ) : Q R ⊆ Q (R+2) :=
  fun _ h => ⟨h.1.trans (by linarith),h.2.trans (by linarith)⟩

theorem box_lap_integrable (hu : ContDiff ℝ 2 u) (R : ℝ) : IntegrableOn (lap u) (Q R) :=
  entropy_integrable ((mixed_cont hu 1 1).add (mixed_cont hu I I)) R

theorem box_gradient_measurable (hu : ContDiff ℝ 2 u) (R t : ℝ) :
    MeasurableSet (Q R ∩ {z | |dx u z| < t ∧ |dy u z| < t}) :=
  (entropy_Q_compact R).measurableSet.inter
    ((isOpen_lt (partial_c1 hu 1).continuous.abs continuous_const).measurableSet.inter
      (isOpen_lt (partial_c1 hu I).continuous.abs continuous_const).measurableSet)

theorem StrictBoxMass.weak (hs : StrictBoxMass R (M+1)) : WeakBoxMass R M := by
  intro δ hδ
  obtain ⟨t,ht,h⟩ := hs δ hδ
  refine ⟨t/2,half_pos ht,?_⟩
  intro u hu hl hx hy
  let S := Q R ∩ {z | |dx u z| < t/2 ∧ |dy u z| < t/2}
  have hm : MeasurableSet S := box_gradient_measurable hu _ _
  have hb : S ⊆ Q R := inter_subset_left
  have hc := hb.trans (box_subset_plus_two R)
  obtain ⟨f,hf,hp,hx',hy',hl',hd⟩ := perturb_choice hu (half_pos ht) hx hy hl
  have hv (z : ℂ) (hz : z ∈ S) : |dx f z| ≤ t ∧ |dy f z| ≤ t := by
    have he := hd z (hc hz) hz.2.1.le hz.2.2.le
    rw [show 2*(t/2) = t from by ring] at he
    exact ⟨he.1.le,he.2.le⟩
  refine lt_of_le_of_lt ?_ (h f hf hp hx' hy' S hm hb
    (fun z hz => (hv z hz).1) (fun z hz => (hv z hz).2))
  exact setIntegral_mono_on ((box_lap_integrable hu R).mono_set hb)
    ((box_lap_integrable hf R).mono_set hb) hm (fun z hz => hl' z (hc hz))

end Directions.Wolff
