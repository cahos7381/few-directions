module

public import Directions.Reduction.CanopyCenter

/-!
# An unconditional continuum of level-set obstructions below three halves
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Canopy

open Filter MeasureTheory Frost Fekete BandGap
open scoped Classical Topology
variable {Q R S T : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β : ℝ} {φ ψ : ℕ → ℕ} {x v : ℂ} {b : ℕ → ℕ}

variable {u : ℕ → ℂ} {a : ℕ → ℂ → ℂ} {F : ℂ → ℝ}
    {E M ε : ℝ} {r : ℕ → ℕ}
open Bearing
variable [IsProbabilityMeasure μ] {p : ℂ} {t : ℝ}

open Wiring

omit [IsProbabilityMeasure μ] in
theorem necessary_ratio (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hg : ∀ᶠ i in atTop, Regular (Q i)) (hv : v.im≠0)
    (hb : Portion Q b β) (hβ : 0<β)
    (hw : Attained Q Q b (fun _ => v) (fun i => cubic (Q i) v) M) :
    3/2 ≤ Λ.real Set.univ + β := by
  obtain ⟨r,E,hr,_,hh⟩ := hw
  apply floor_ratio h hd _ hb
  filter_upwards [hg,small_rank hb hβ hr,hh (M-1) (by linarith)] with i hi hl hu
  exact rank_forces hi hv hl hu

theorem plateau (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hg : ∀ᶠ i in atTop, Regular (Q i)) (hv : v.im≠0)
    (hβ : 0<β) (hl : β<1) (hm : Λ.real Set.univ + β < 3/2) :
    ∃ (ν : Measure ℂ) (a : ℝ), ν≤μ ∧ ν.real Set.univ=β ∧
      0 < (μ-ν) {x | U (μ+(μ-ν)+(μ-ν)) v x=a} := by
  have hb := fraction h hβ
  have ha := cubic_tracks h hd (tendsto_const_nhds (x:=v)) hv
  obtain ⟨ψ,J,ρ,c',hψ,hj,_,_,htrial⟩ := trial (a:=fun i => cubic (Q i) v) h
    (tendsto_const_nhds (x:=v)) hv
    (Eventually.of_forall fun i x _ => cubic_ne hv _ _) ha (cubic_continuous h Λ hv) hb hβ (by simpa)
  have hn : ¬Level μ ρ v (cubicField μ Λ v) c' := by
    intro he
    exact hm.not_ge (necessary_ratio (along h hψ) (line_along hd hψ)
      (hψ.tendsto_atTop.eventually hg) hv (hb.along hψ) hβ (htrial he))
  refine ⟨ρ,c'+2*Bearing.potential Λ v,hj.le,hj.mass,?_⟩
  apply pos_iff_ne_zero.mpr
  intro hz
  apply hn
  have := hj.finite
  let η := μ-ρ
  have he : η ≤ μ := Measure.sub_le
  have hh : η+ρ=μ := Measure.sub_add_cancel_of_le hj.le
  have hu : ∀ᵐ x ∂η, U (μ+η+η) v x≠c'+2*Bearing.potential Λ v := by
    apply ae_iff.mpr
    simpa only [not_ne_iff] using hz
  filter_upwards [hu] with x hx
  have hμ := HarmonicView.view_log h hv x
  have hk := hμ.mono_measure he
  have hf : U η v x + U ρ v x = U μ v x := by
    rw [← potential_sum hk (hμ.mono_measure hj.le),hh]
  rw [potential_sum (hμ.add_measure hk) hk,potential_sum hμ hk] at hx
  unfold barrier cubicField
  intro ha'
  exact hx (by linarith)

end Canopy

end Directions
