/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalConvert
public import Lift30.Local.LocalResidues
public import Lift30.RatioObstruction

/-!
# The archimedean and finite places on each invariant field branch
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.LocalPlaces

open Rank LatticeGap Projective

theorem countable_places (K : Type) [Field K] [NumberField K] : Countable (Place K) := by
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion fun n => (small K n).finite_toSet.countable).mono
  intro v _
  exact Set.mem_iUnion.mpr ⟨residuePrime v,small_iff.mpr le_rfl⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Flow Ω} {P : Ω → Profile} {K : IntermediateField ℚ ℝ} [NumberField K]

theorem archimedean (h : LocalPlaces) (hr : LocalRowLaw F μ P)
    (hk : ∀ᵐ ω ∂μ, Known K (P ω)) :
    ∀ᵐ ω ∂μ, ∀ (Q : ℤ → K × K) (C : Chart) (b : ℂ) (x y : Tail.Active (P ω).grid → K),
      Tail.Represents K.val Q (P ω).V (P ω).U C b → Tail.Axis (P ω).grid Q x y →
      Tail.ArchAlternatives (P ω).grid (P ω).V x y Q K.val := by
  have := countable_field K
  have he : ∀ᵐ ω ∂μ, ∀ φ : K →ₐ[ℚ] ℂ,
      LocalResult (P ω) (point K (P ω)) (dir K (P ω)) φ.toRingHom :=
    ae_all_iff.mpr fun φ => h hr (hr.coordinates hk) φ.toRingHom
  filter_upwards [hk,he] with ω hw hl Q C b x y hq hd φ _
  obtain ⟨m,hm⟩ := hw.rechart hq
  rcases hl φ with ⟨ν,hν⟩ | ⟨η,hη,V,Y,d,hs,hf,hc,hy⟩
  · exact Or.inl (affine_law hm hν)
  refine Or.inr ⟨η,hη,fun j => d j.val,V,Y,hs,hf,?_,?_⟩
  · exact convert_clock (t:=Subtype.val) (hw.rechart_ray hm hd) hc
  intro i l j he'
  rw [hy i l he'.1,he'.2]

theorem finite_place (h : LocalPlaces) (hr : LocalRowLaw F μ P)
    (hk : ∀ᵐ ω ∂μ, Known K (P ω)) (v : Place K) (hb : 1 < (2:NNReal)) :
    ∀ᵐ ω ∂μ, ∀ (Q : ℤ → K × K) (C : Chart) (b : ℂ),
      Tail.Represents K.val Q (P ω).V (P ω).U C b →
      ∃ ν : ProbabilityMeasure (ℝ × ℝ),
        Tendsto (rankLaw (fun i => (v.adicAbv hb (Q i).1,v.adicAbv hb (Q i).2))) atTop (𝓝 ν) := by
  have := countable_field K
  obtain ⟨E,hE,hP,φ,hφ,hu⟩ := Adic.local_field v hb
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  filter_upwards [hk,h hr (hr.coordinates hk) φ] with ω hw hl Q C b hq
  obtain ⟨m,hm⟩ := hw.rechart hq
  rcases hl with ⟨ν,hν⟩ | ⟨η,hη,V,Y,d,hs,_⟩
  · obtain ⟨ν',hν'⟩ := affine_law hm hν
    simpa only [hφ] using law_map hν'
      (show Continuous (fun z : E × E => (‖z.1‖,‖z.2‖)) by fun_prop)
  exact (Tail.impossible_ultra hs hu).elim

theorem finite (h : LocalPlaces) (hr : LocalRowLaw F μ P)
    (hk : ∀ᵐ ω ∂μ, Known K (P ω)) :
    ∀ᵐ ω ∂μ, ∀ (Q : ℤ → K × K) (C : Chart) (b : ℂ),
      Tail.Represents K.val Q (P ω).V (P ω).U C b → Tail.FiniteAlternatives Q := by
  have := countable_places K
  have hb : 1 < (2:NNReal) := by norm_num
  have he := ae_all_iff.mpr fun v => h.finite_place hr hk v hb
  filter_upwards [he] with ω hw Q C b hq v
  exact Or.inl ⟨2,hb,hw v Q C b hq⟩

end Directions.BandGap.Lift.LocalPlaces
