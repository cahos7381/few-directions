module

public import Directions.Rigidity.Mantle27MarkedLimit

/-!
# A common angular limit simultaneous in both test densities
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ} {f g : ℂ → ℝ}
  {t : ℕ → ℝ}

structure AngularData (μ : Measure ℂ) (s C : ℝ) (𝒜 : Set (Set ℂ))
    (R : (ℂ → ℝ) → ℂ → ℝ) : Prop where
  view : GoodView μ s C 𝒜
  means : Means μ C 𝒜 (markedDensity μ s) R

theorem ae_goodView (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) :
    ∀ᵐ s : ℝ, ∃ C 𝒜, GoodView μ s C 𝒜 := by
  obtain ⟨𝒜,hc,hd⟩ := exists_countable_measureDense μ
  have hm : ∀ᵐ s : ℝ, ∀ S ∈ 𝒜, ∀ᵐ p ∂μ, ∃ L, BoxData (seen μ S p) s L :=
    (ae_ball_iff hc).mpr fun S hs => ae_seen_differentiates μ (hd.measurable S hs)
  filter_upwards [hm,boxData_ae σ] with s hs hσ
  obtain ⟨C,hC⟩ := hσ.rowBounds hv
  exact ⟨C,𝒜,hd,hC,hs⟩

theorem test_heights :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝[>] 0) := by
  refine ⟨fun n => 1/((n:ℝ)+1),fun _ => by positivity,?_⟩
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall (fun n => show 0 < 1/((n:ℝ)+1) by positivity)⟩

/-- The exceptional set depends only on the point and direction measures.
Every measurable fraction is allowed afterwards, including slope-dependent
fractions. No disintegration theorem is needed. -/
theorem ae_angularData (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) :
    ∀ᵐ s : ℝ, ∃ C 𝒜 R, AngularData μ s C 𝒜 R := by
  filter_upwards [ae_goodView hv] with s hs
  obtain ⟨C,𝒜,h⟩ := hs
  obtain ⟨t,hp,ht⟩ := test_heights
  obtain ⟨R,hr⟩ := (h.limits hp ht).1.means
  exact ⟨C,𝒜,R,h,hr⟩

theorem AngularData.cross (h : AngularData μ s C 𝒜 R)
    (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝[>] 0)) :
    CrossTests μ (edgeKernel s ∘ t) (rowPair μ C R) ∧
      CrossTests μ (boxEdge s ∘ t) (rowPair μ C R) :=
  ⟨(h.view.limits hp ht).1.cross h.means,(h.view.limits hp ht).2.cross h.means⟩

theorem AngularData.strong (h : AngularData μ s C 𝒜 R) (hf : Fraction μ f)
    (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝[>] 0)) :
    StrongTests μ (fun n => potential μ (edgeKernel s (t n)) f) (response C R f) ∧
      StrongTests μ (fun n => potential μ (boxEdge s (t n)) f) (response C R f) :=
  ⟨(h.view.limits hp ht).1.strong h.means hf,(h.view.limits hp ht).2.strong h.means hf⟩

theorem AngularData.symmetric (h : AngularData μ s C 𝒜 R) (hf : Fraction μ f) (hg : Fraction μ g) :
    rowPair μ C R f g = rowPair μ C R g f := by
  obtain ⟨t,hp,ht⟩ := test_heights
  exact (h.view.limits hp ht).1.symmetric h.means hf hg

end Directions.Mantle
