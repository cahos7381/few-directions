/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankRead

public import Lift30.Ranks.RankMaximum

public import Mathlib.Tactic.LinearCombination

/-!
# The finite realization of a single triangle gives threshold transitivity
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

def Realizes (d : Diagram) (t X U : Clock) : Prop :=
  ∀ x y, x ≠ y → ∀ᶠ n in atTop,
    U n x - U n y = (X n x - X n y)*t n (d.hit x y)

variable {d : Diagram} {s : Scale} {t X U : Clock} {x y z : ℤ} {v : ℤ → ℝ}

theorem Realizes.triangle (h : Realizes d t X U) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∀ᶠ n in atTop, (X n x-X n z)*(t n (d.hit x z)-t n (d.hit x y)) =
      (X n y-X n z)*(t n (d.hit y z)-t n (d.hit x y)) := by
  filter_upwards [h _ _ hxy,h _ _ hyz,h _ _ hxz] with n ha hb hc
  linear_combination ha + hb - hc

theorem Realizes.triangles (h : Realizes d t X U) (hr : Reads s t)
    (hv : ∀ x, Tendsto (fun n => X n x) atTop (𝓝 (v x))) (hi : Injective v) :
    d.Triangles s := by
  intro x y z hxy hyz hxz e he
  obtain ⟨c,hc⟩ := hr.finite_of_linked he
  have ht := (hv x).sub (hv z)
  have hn := sub_ne_zero.mpr (hi.ne hxz)
  have hq := ((hv y).sub (hv z)).div ht hn
  apply hr.linked_iff.mpr
  refine ⟨_,(hq.mul hc).congr' ?_⟩
  filter_upwards [ht.eventually_ne hn,h.triangle hxy hyz hxz] with n hd he
  change X n x - X n z ≠ 0 at hd
  change (X n y - X n z) / (X n x - X n z) * lag t e (d.hit x y) (d.hit y z) n =
    lag t e (d.hit x y) (d.hit x z) n
  unfold lag
  rw [← mul_div_assoc,div_mul_eq_mul_div,← he,mul_div_cancel_left₀ _ hd]

def Realizable (d : Diagram) (s : Scale) : Prop :=
  ∃ (t X U : Clock) (v : ℤ → ℝ), Reads s t ∧ Realizes d t X U ∧
    (∀ x, Tendsto (fun n => X n x) atTop (𝓝 (v x))) ∧ Injective v

theorem Realizable.triangles (h : Realizable d s) : d.Triangles s := by
  obtain ⟨t,X,U,v,ht,hr,hv,hi⟩ := h
  exact hr.triangles ht hv hi

theorem maximum_of_realizations {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T F : Ω → Ω} {S : Ω → Scale} {V : Ω → ℝ} {A : Set Ω}
    (ht : MeasurePreserving T μ μ) (hf : MeasurePreserving F μ μ)
    (hA : MeasurableSet A) (hs : Scale.Observable S) (hv : Measurable V)
    (hn : ∀ᵐ ω ∂μ, ω ∈ A → T ω ∈ A ∧ (S ω).Next (S (T ω)))
    (hd : ∀ᵐ ω ∂μ, ω ∈ A → ∃ (d : Diagram) (v : ℤ → ℝ),
      (∀ j i, |d.rank j i - i| ≤ |j|+1) ∧ Realizable d (S ω) ∧ d.Drifts v ∧
      Injective v ∧ ∀ n : ℕ, v n = V (F^[n] ω)) :
    ∀ᵐ ω ∂μ, ω ∈ A → ∃ h : ℤ, ∀ e : ℤ, (S ω).le e h := by
  apply maximum_ae ht hf hA hs hv hn
  filter_upwards [hd] with ω hw ha
  obtain ⟨d,v,hm,hr,hv,hi,he⟩ := hw ha
  exact ⟨d,v,Diagram.proper_of_movement hm,hr.triangles,hv,hi,he⟩

end Directions.BandGap.Lift.Rank
