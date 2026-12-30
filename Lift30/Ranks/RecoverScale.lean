/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RecoverAnchor

/-!
# Recovering a measurable horizontal coordinate fixed along every particle
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Function

namespace Gauge
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Flow Ω}
  {σ τ v w : ℤ → ℝ} {e : ℤ ≃ ℤ} {r : ℝ} {a b : ℝ}
  {V : Ω → ℤ → ℝ}


def scaled (σ v : ℤ → ℝ) (p : ℚ × ℚ) (i : ℤ) :=
  (v i-anchor σ v p.2)/(anchor σ v p.1-anchor σ v p.2)

def frame (σ v : ℤ → ℝ) := scaled σ v (cuts (index σ))

theorem gap {p : ℚ × ℚ} (h : Opposite v σ) (hp : Fits σ p) :
    admissible σ v p.1 ∧ admissible σ v p.2 ∧ anchor σ v p.2 < anchor σ v p.1 := by
  obtain ⟨i,j,k,l,hi,hj,hjk,hk,hl⟩ := hp
  have h₁ := good h hi hj
  have h₂ := good h hk hl
  exact ⟨h₁,h₂,lt_of_le_of_lt (above h₂ fun _ hu => (h (hk.trans hu)).le)
    ((h hjk).trans_le (below h₁ hj))⟩

theorem frame_pos (h : Opposite v σ) (hi : Injective σ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ i, frame σ v i = a*v i+b := by
  let p := cuts (index σ)
  let y := anchor σ v p.2
  let z := anchor σ v p.1
  have hz : 0 < z-y := sub_pos.mpr (gap h (fits_index hi)).2.2
  refine ⟨(z-y)⁻¹,-((z-y)⁻¹ * y),inv_pos.mpr hz,fun i => ?_⟩
  change (v i-y)/(z-y) = _
  rw [div_eq_inv_mul,mul_sub,sub_eq_add_neg]

theorem frame_move (h : Opposite v σ) (g : Opposite w τ) (hi : Injective σ)
    (hs : ∀ i, τ (e i) = σ i) (hw : ∀ i, w (e i) = a*v i+b) (i : ℤ) :
    frame τ w (e i) = frame σ v i := by
  have hp := fits_index hi
  have ha : 0 < a := by
    obtain ⟨_,j,k,_,_,_,hk,_⟩ := hp
    have he : τ (e j) < τ (e k) := by rwa [hs,hs]
    have hu := g he
    rw [hw,hw] at hu
    exact pos_of_mul_pos_left (b := v j-v k) (by rw [mul_sub];linarith) (sub_nonneg.mpr (h hk).le)
  obtain ⟨hs₁,hs₂,_⟩ := gap h hp
  obtain ⟨ht₁,ht₂,_⟩ := gap g ((fits_move hs _).mp hp)
  rw [frame,frame,index_move hs,scaled,scaled,hw,anchor_move hs₁ ht₁ hs ha hw,
    anchor_move hs₂ ht₂ hs ha hw,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,
    ← mul_sub,← mul_sub,mul_div_mul_left _ _ ha.ne']

theorem measurable_frame (hs : F.Stationary μ)
    (hv : ∀ i, Measurable fun x => V x i) (i : ℤ) :
    Measurable (fun x => frame (F.speed x) (V x) i) := by
  refine Measurable.find (p := fun n x => candidate (F.speed x) n)
    (f := fun n x => scaled (F.speed x) (V x) (cuts n) i) ?_
    (measurable_candidate hs) (fun x => exists_index (F.speed x))
  intro n
  exact ((hv i).sub (measurable_anchor hs hv _)).div
    ((measurable_anchor hs hv _).sub (measurable_anchor hs hv _))

end Gauge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Flow Ω} {V : Ω → ℤ → ℝ}

theorem recover_scale (hV : LocalHorizontal F μ V)
    (ho : ∀ᵐ x ∂μ, Opposite (V x) (F.speed x)) (hs : F.Stationary μ)
    (hi : ∀ᵐ x ∂μ, Injective (F.speed x)) :
    ∃ X : Ω → ℤ → ℝ, (∀ i, Measurable fun x => X x i) ∧
      (∀ t k, ∀ᵐ x ∂μ, ∀ i, X (F.root x t k) (F.rank x t i-k) = X x i) ∧
      ∀ᵐ x ∂μ, ∃ a b : ℝ, 0 < a ∧ ∀ i, X x i = a*V x i+b := by
  refine ⟨fun x => Gauge.frame (F.speed x) (V x),Gauge.measurable_frame hs hV.measurable,?_,?_⟩
  · intro t k
    filter_upwards [ho,hi,hV.shift t k,(hs.root t k).quasiMeasurePreserving.ae ho]
      with x hx hi' h ht i
    obtain ⟨a,b,_,hw⟩ := h
    exact Gauge.frame_move (e := F.relabel x t k) hx ht hi' (F.speed_root x t k) hw i
  exact (ho.and hi).mono fun _ hx => Gauge.frame_pos hx.1 hx.2

end Directions.BandGap.Lift.Rank
