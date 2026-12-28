module

public import Directions.Reduction.Mantle27Local

/-!
# Uniform vanishing of the normal derivative of a real analytic field
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open scoped ComplexConjugate
variable {F : ℂ → ℂ} {R T ε x : ℝ}

/-- A tube in which one predicate holds uniformly over a compact parameter. -/
theorem compact_eventually {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {y : Y} {p : X × Y → Prop} (hc : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (x,y), p z) :
    ∀ᶠ b in 𝓝 y, ∀ a ∈ K, p (a,b) := by
  have hs : K ×ˢ ({y} : Set Y) ⊆ interior {z | p z} := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change b = y at hb
    subst b
    exact mem_interior_iff_mem_nhds.mpr (h a ha)
  obtain ⟨u,v,_,hv,hu,hy,hp⟩ :=
    generalized_tube_lemma hc isCompact_singleton isOpen_interior hs
  filter_upwards [hv.mem_nhds (hy (mem_singleton y))] with b hb a ha
  exact interior_subset (hp (show (a,b) ∈ u ×ˢ v from ⟨hu ha,hb⟩))

def liftZ (a b : ℝ) : ℂ := a + b * Complex.I

theorem liftZ_conj (a b : ℝ) : conj (liftZ a b) = liftZ a (-b) := by
  simp [liftZ]

theorem normal_increment {a b : ℝ} {L : ℂ →L[ℂ] ℂ}
    (h₁ : ‖F (liftZ a b) - F a - L (liftZ a b - a)‖ ≤ ε * ‖liftZ a b - a‖)
    (h₂ : ‖F (liftZ a (-b)) - F a - L (liftZ a (-b) - a)‖ ≤ ε * ‖liftZ a (-b) - a‖)
    (hs : F (conj (liftZ a b)) = conj (F (liftZ a b))) :
    |(F (liftZ a b)).re - (F a).re| ≤ ε * |b| := by
  have hp : liftZ a b - a = b * Complex.I := by simp [liftZ]
  have hm : liftZ a (-b) - a = -(b * Complex.I) := by simp [liftZ]
  rw [liftZ_conj] at hs
  rw [hp,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at h₁
  rw [hm,map_neg,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,hs] at h₂
  have hp' := (Complex.abs_re_le_norm _).trans h₁
  have hm' := (Complex.abs_re_le_norm _).trans h₂
  simp only [Complex.sub_re,Complex.neg_re,Complex.conj_re,abs_le] at hp' hm'
  rw [abs_le]
  constructor <;> linarith

theorem normal_increment_near
    (hf : AnalyticAt ℂ F x)
    (hs : ∀ z : ℂ, ‖z‖ < R → F (conj z) = conj (F z))
    (hx : |x| < R) (he : 0 < ε) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), |(F (liftZ p.1 p.2)).re - (F p.1).re| ≤ ε * |p.2| := by
  have h := hf.hasStrictDerivAt.hasStrictFDerivAt.isLittleO.bound he
  have hp : Tendsto (fun p : ℝ × ℝ => (liftZ p.1 p.2, (p.1:ℂ))) (𝓝 (x,0)) (𝓝 ((x:ℂ),x)) := by
    simpa [liftZ] using (show Continuous
      (fun p : ℝ × ℝ => (liftZ p.1 p.2, (p.1:ℂ))) from by unfold liftZ; fun_prop).tendsto (x,0)
  have hm : Tendsto (fun p : ℝ × ℝ => (liftZ p.1 (-p.2), (p.1:ℂ))) (𝓝 (x,0)) (𝓝 ((x:ℂ),x)) := by
    simpa [liftZ] using (show Continuous
      (fun p : ℝ × ℝ => (liftZ p.1 (-p.2), (p.1:ℂ))) from by unfold liftZ; fun_prop).tendsto (x,0)
  have ht := (continuous_fst.continuousAt.tendsto.comp hp).norm.eventually (gt_mem_nhds (show ‖(x:ℂ)‖ < R by simpa using hx))
  filter_upwards [hp.eventually h,hm.eventually h,ht] with p h₁ h₂ h₃
  exact normal_increment h₁ h₂ (hs _ h₃)

theorem normal_increment_uniform
    (hf : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hs : ∀ z : ℂ, ‖z‖ < R → F (conj z) = conj (F z))
    (hT : T < R) (he : 0 < ε) :
    ∀ᶠ b in 𝓝 (0:ℝ), ∀ a : ℝ, |a| ≤ T → |(F (liftZ a b)).re - (F a).re| ≤ ε * |b| := by
  suffices h : ∀ᶠ b in 𝓝 (0:ℝ), ∀ a ∈ Icc (-T) T,
      |(F (liftZ a b)).re - (F a).re| ≤ ε * |b| from
    h.mono fun b hb a ha => hb a (abs_le.mp ha)
  apply compact_eventually (p := fun p : ℝ × ℝ =>
    |(F (liftZ p.1 p.2)).re - (F p.1).re| ≤ ε * |p.2|) isCompact_Icc
  intro x hx
  have ht := (abs_le.mpr hx).trans_lt hT
  exact normal_increment_near (hf.analyticAt
    (Metric.isOpen_ball.mem_nhds (by simpa using ht))) hs ht he

end Directions.Mantle
