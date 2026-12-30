/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalStabilize

/-!
# Transporting a projective chart and rescaling its two coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Rank Average

variable {Ω K E Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    [Field K] [NormedField E] [MeasurableSpace E] [ProperSpace E] [BorelSpace E]
    {μ : Measure Ω} {F : Flow Ω} {P : Ω → Profile}
    {Q D : Ω → ℤ → K × K} {g : Ω → Projective.Matrix K}
    {V W Y S : Ω → ℤ → E} {φ : K →+* E} {ν : Measure (Ω × Z)} {G : Flow (Ω × Z)}

theorem LocalCoordinates.ac {ρ : Measure Ω} (hc : LocalCoordinates F μ Q D g) (h : ρ ≪ μ) :
    LocalCoordinates F ρ Q D g :=
  ⟨hc.q_sets,hc.d_sets,hc.g_sets,h.ae_le hc.zero,h.ae_le hc.free,h.ae_le hc.nonzero,
    h.ae_le hc.reads,h.ae_le hc.fibers,h.ae_le hc.total,fun a => h.ae_le (hc.spatial a),
    h.ae_le hc.temporal⟩

omit [ProperSpace E] [BorelSpace E] in
theorem StableHorizontal.horizontal (hv : StableHorizontal F μ V) : LocalHorizontal F μ V := by
  refine ⟨hv.measurable,hv.injective,?_⟩
  intro t k
  filter_upwards [hv.shift t k] with ω hw
  exact ⟨1,0,one_ne_zero,by simp only [one_mul,add_zero,hw,implies_true]⟩

omit [ProperSpace E] [BorelSpace E] in
theorem LocalCover.chart (h : LocalCover F G μ ν) (hd : LocalChartData F μ P Q D φ V Y S) :
    LocalChartData G ν (P ∘ Prod.fst) (Q ∘ Prod.fst) (D ∘ Prod.fst) φ
      (V ∘ Prod.fst) (Y ∘ Prod.fst) (S ∘ Prod.fst) := by
  refine ⟨h.horizontal hd.horizontal,fun i => (hd.measurableY i).comp measurable_fst,
    fun j => (hd.measurableS j).comp measurable_fst,h.projection.ae hd.projective,
    h.projection.ae hd.link,h.projection.ae hd.zero,?_,?_,h.projection.ae hd.affine⟩
  · intro k
    filter_upwards [h.projection.ae (hd.spatial k)] with p hw
    simpa only [Function.comp_apply,h.space] using hw
  intro t
  filter_upwards [h.projection.ae (hd.recenter t)] with p hw
  simpa only [Function.comp_apply,h.time] using hw

theorem LocalChartData.rescale (hd : LocalChartData F μ P Q D φ V Y S)
    (hw : StableHorizontal F μ W) {a b : Ω → E} (ha : Measurable a)
    (he : ∀ᵐ ω ∂μ, a ω ≠ 0 ∧ ∀ i, W ω i = a ω*V ω i+b ω) :
    LocalChartData F μ P Q D φ W (fun ω i => a ω*Y ω i) S := by
  refine ⟨hw.horizontal,fun i => ha.mul (hd.measurableY i),hd.measurableS,hd.projective,
    ?_,hd.zero,hd.spatial,hd.recenter,?_⟩
  · filter_upwards [he,hd.link] with ω hω hl i l hil
    rw [hω.2,hω.2,← mul_sub,hl i l hil]
    ring
  filter_upwards [he,hd.affine] with ω hω hf
  obtain ⟨u,v,w,x,y,z,hf⟩ := hf
  refine ⟨u/a ω,v/a ω,w-u/a ω*b ω,x/a ω,y/a ω,z-x/a ω*b ω,?_⟩
  intro i
  rw [hf,hω.2]
  have h := hω.1
  apply Prod.ext <;> simp only <;> field_simp <;> ring

end Directions.BandGap.Lift
