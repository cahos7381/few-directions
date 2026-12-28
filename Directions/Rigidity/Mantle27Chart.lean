module

public import Directions.Rigidity.Mantle27Pencil

/-!
# Moving the almost-everywhere trace identity through real circles
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Metric Real
open scoped ComplexConjugate

variable {G : ℂ → ℝ} {F : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {μ : Measure ℝ}
  {U V : Set ℝ} {T x t : ℝ}

theorem translated_ae {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [SFinite ρ]
    {u : Ω → ℝ} (hu : Measurable u) {P : ℝ → Prop} (hp : ∀ᵐ x : ℝ, P x) :
    ∀ᵐ x : ℝ, ∀ᵐ θ ∂ρ, P (x+u θ) := by
  obtain ⟨N,hsub,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have h₀ : ∀ᵐ x : ℝ, x ∈ Nᶜ := by rw [ae_iff]; simpa using hn
  have h₁ : ∀ᵐ x : ℝ, ∀ᵐ θ ∂ρ, x+u θ ∈ Nᶜ := by
    rw [Measure.ae_ae_comm (hm.compl.preimage
      (measurable_fst.add (hu.comp measurable_snd)))]
    exact ae_of_all _ fun θ =>
      (measurePreserving_add_right volume (u θ)).quasiMeasurePreserving.ae h₀
  exact h₁.mono fun _ hx => hx.mono fun _ hθ => by
    by_contra h
    exact hθ (hsub h)

def ChartEq (G : ℂ → ℝ) (μ : Measure ℝ) (F : ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (V : Set ℝ) (T : ℝ) : Prop :=
  ∀ᵐ x : ℝ, x ∈ V → ∀ h ∈ Ioo (0:ℝ) T,
    G (liftZ x h) = F x + h * (slopeMean μ x h - D x h)

theorem ChartEq.move (h : ChartEq G μ F D V T) (ht : t ∈ Ioo (0:ℝ) T)
    {u : ℝ → ℝ} (hu : Measurable u) (hb : ∀ θ, |u θ| ≤ 1) :
    ∀ᵐ x : ℝ, closedBall x T ⊆ V → ∀ᵐ θ ∂turn,
      G (liftZ (x+t*u θ) (t*rise θ)) =
        F (x+t*u θ) + t*rise θ * (slopeMean μ (x+t*u θ) (t*rise θ) -
          D (x+t*u θ) (t*rise θ)) := by
  filter_upwards [translated_ae (ρ := turn) (measurable_const.mul hu :
    Measurable (fun θ => t*u θ)) h] with x hx hs
  filter_upwards [hx,rise_pos] with θ hθ hr
  have he : x+t*u θ ∈ closedBall x T := by
    rw [mem_closedBall,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos ht.1]
    exact (mul_le_of_le_one_right ht.1.le (hb θ)).trans ht.2.le
  exact hθ (hs he) _ ⟨mul_pos ht.1 hr,
    (mul_le_of_le_one_right ht.1.le (abs_sin_le_one θ)).trans_lt ht.2⟩

def arcDifference (G : ℂ → ℝ) (F : ℝ → ℝ) (x t θ : ℝ) :=
  (G (circleMap x t θ) + G (circleMap x (-t) θ) - 2*F x)/t

theorem ChartEq.pair (h : ChartEq G μ F D V T) (ht : t ∈ Ioo (0:ℝ) T)
    (hs : ∀ z, G (conj z) = G z) :
    ∀ᵐ x : ℝ, closedBall x T ⊆ V →
      (fun θ => normalPair μ F D x t (Real.cos θ) (rise θ)) =ᵐ[turn]
        arcDifference G F x t := by
  filter_upwards [h.move ht continuous_cos.measurable abs_cos_le_one,
    h.move ht continuous_cos.neg.measurable (fun θ => by simpa using abs_cos_le_one θ)]
    with x hx hy hV
  filter_upwards [hx hV,hy hV] with θ hx' hy'
  simp only [Pi.neg_apply] at hy'
  have hh := arc_reflect hs x t θ ht.1
  change normalPair μ F D x t (Real.cos θ) (rise θ) = arcDifference G F x t θ
  rw [arcDifference,hh.1,hh.2,hx',hy',normalPair]
  have ht₀ := ht.1.ne'
  field_simp
  ring

end Directions.Mantle
