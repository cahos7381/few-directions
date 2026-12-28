module

public import Directions.Reduction.FeketeCost

/-!
# Threshold separation and low rank restoration on converging samples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Fekete Frost MaxVol Plex Filter MeasureTheory Matrix
open scoped Classical Topology Matrix

variable {v x y z : ℂ} {w : ℂ → ℂ} {P A S : Finset ℂ} {l n : ℕ}
variable {ι : Type*} {L : Filter ι} {Q R I J : ι → Finset ℂ}
  {μ ν : Measure ℂ} {C α B : ℝ} {u : ι → ℂ} {a : ι → ℂ → ℂ}
  {f g : ι → ℂ → ℝ} {F G : ℂ → ℝ}


theorem jamison_exchange_maximum (hv : v.im≠0) (hw : ∀ x∈A, w x≠0) (hl : l≤A.card) :
    ∃ S, S.card=l ∧ Chosen v w A S :=
  choose_maximum hv hw hl

theorem jamison_exchange_restore (hn : 3≤n) (ha : A.card≤n) (h : Chosen v w A S)
    (he : S.card=l) {D : ℝ} (hc : Control n v w S D) :
    ∃ Z : Matrix (Fin l) (Fin l) ℂ, Z.rank ≤ 2*cost n v w A S ∧ Entries Z (room D n) ∧
      score v w S / 2 ≤ ‖(hankelOn A v w l + Z).det‖ :=
  lift_cost hn ha h he hc

theorem jamison_exchange_bound {k : ℕ} {Z : Matrix (Fin l) (Fin l) ℂ} {D b : ℝ}
    (ha : A.card≤n) (h : Chosen v w A S) (he : S.card=l)
    (hc : Control n v w S D) (hz : Z.rank≤k) (hb : 0≤b) (hZ : Entries Z b) :
    ‖(hankelOn A v w l + Z).det‖ ≤ score v w S * Fekete.loss D n l k (A \ S).card b :=
  lift_upper ha h he hc hz hb hZ

variable [L.NeBot] [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem jamison_exchange_limit (h : Cloud L Q I μ C α B)
    (k : Cloud L Q (fun i => R i \ I i) ν C α B) (hr : ∀ᶠ i in L, R i⊆Q i)
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F)
    (hp : μ≠0) :
    (∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i in L, Control (Q i).card (u i) (a i) (I i) D) ∧
    Tendsto (fun i => Real.log (score (u i) (a i) (I i)) / ((Q i).card:ℝ)^2) L
      (𝓝 (energy μ μ v + ∫ x, F x ∂μ)) ∧
    ∃ c : ℝ, (∀ x∈BandGap.live μ, barrier μ v F x≤c) ∧
      (∀ y∈BandGap.live ν, c≤barrier μ v F y) ∧
      (ν {y | barrier μ v F y=c}=0 →
        Tendsto (fun i => cost (Q i).card (u i) (a i) (R i) (I i) / ((Q i).card:ℝ)) L
          (𝓝 0)) := by
  obtain ⟨c,hx,hy⟩ := Fekete.threshold h k hr hu hv hs ha hf hp
  refine ⟨control h hu hv hs ha hf,score_limit h hu hv hs ha hf,c,hx,hy,fun hz => ?_⟩
  refine cost_limit h fun ε he => screening h k hr hu hv hs ha hf hx ?_ he
  have hn : ∀ᵐ y ∂ν, barrier μ v F y≠c := ae_iff.mpr (by simpa using hz)
  filter_upwards [BandGap.live_ae ν,hn] with y hl hy'
  exact (hy y hl).lt_of_ne (Ne.symm hy')

end Directions
