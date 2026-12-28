module

public import Directions.Classification.Escape28Angles
public import Directions.Classification.Escape28Radius

/-!
# Joint compactness for unnormalized general-position samples with $\limsup m/n<2$
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.BandGap.Escape28

open Wiring Wiring.Sectors OpenAngle28

variable {P : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c : ℝ}

structure Limit (Q : ℕ → Finset ℂ) (μ Λ : Measure ℂ) (B c : ℝ) : Prop where
  nonempty : ∀ i, (Q i).Nonempty
  size : Tendsto (fun i => (Q i).card) atTop atTop
  regular : ∀ i, Regular (Q i)
  isotropic : ∀ i, Isotropic (Q i)
  bounded : ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ B
  nochief : ∀ i, ¬ Chief (Q i) 2
  probability : IsProbabilityMeasure μ
  limit : EmpiricalLimit Q μ
  diffuse : NullSingletonClass μ
  graph : NoReconstruction μ
  line : ∀ p d, μ (rayLine p d) = 0
  secants : ∀ᵐ p ∂μ, p ∈ live μ ∧ TwoLimits (live μ) p
  finite : IsFiniteMeasure Λ
  unit : ∀ᵐ d ∂Λ, ‖d‖ = 1
  mass : Λ.real Set.univ ≤ c
  ratio : Tendsto (fun i => directionRatio (Q i)) atTop (𝓝 (Λ.real Set.univ))
  weak : DirectionLimit Q Λ
  observer : ∀ p, Accumulates Q p → visible μ p ≤ Λ
  support : ∀ p ∈ live μ, visible μ p ≤ active μ Λ
  fibres : ∃ κ, Sectors μ Λ κ

theorem assembled [IsProbabilityMeasure μ] [IsFiniteMeasure Λ]
    (hp : ∀ i, (P i).Nonempty) (hs : Tendsto (fun i => (P i).card) atTop atTop)
    (hg : ∀ i, Regular (P i)) (hn : ∀ i, Isotropic (P i))
    (hb : ∀ i, ∀ p ∈ P i, ‖p‖ ≤ B) (hf : ∀ i, ¬ Chief (P i) 2)
    (he : EmpiricalLimit P μ) (hw : DirectionLimit P Λ)
    (hu : ∀ᵐ d ∂Λ, ‖d‖ = 1) (hΛ : Λ.real Set.univ ≤ c)
    (hm : Upper P c) (hc : c < 2) : Limit P μ Λ B c := by
  have hd (i) (x) (hx : x ∈ P i) (y) (hy : y ∈ P i) : ‖x-y‖ ≤ B+B :=
    norm_sub_le_of_le (hb i x hx) (hb i y hy)
  obtain ⟨h₀,h₁,h₂⟩ := diffuse he hp hn hd hg hs hf hm hc
  have ho (p) (h : Accumulates P p) := visible_le (fun i => (hg i).gen) hp hb he hw h
  have hv (p) (h : p ∈ live μ) := ho p (live_accumulates hp he h)
  have hr : Tendsto (fun i => directionRatio (P i)) atTop (𝓝 (Λ.real Set.univ)) := by
    simpa only [directionRatio,Frost.average,sum_const,nsmul_eq_mul,mul_one,
      integral_const,smul_eq_mul] using hw (fun _ => 1) continuous_const
  exact ⟨hp,hs,hg,hn,hb,hf,inferInstance,he,h₀,h₁,h₂,two_limits_ae he hn hd h₁,
    inferInstance,hu,hΛ,hr,hw,ho,active_visibility hv,
    sector_existence hu hv (Tint.bounded hp hb he) h₂ h₁⟩

theorem normalized (hp : ∀ i, (P i).Nonempty) (hs : Tendsto (fun i => (P i).card) atTop atTop)
    (hg : ∀ i, Regular (P i)) (hn : ∀ i, Isotropic (P i))
    (hb : ∀ i, ∀ p ∈ P i, ‖p‖ ≤ B) (hf : ∀ i, ¬ Chief (P i) 2)
    (hm : Upper P c) (hc : c < 2) :
    ∃ (φ : ℕ → ℕ) (μ Λ : Measure ℂ), StrictMono φ ∧ Limit (P ∘ φ) μ Λ B c := by
  have hball (i : ℕ) : (↑(P i) : Set ℂ) ⊆ Metric.closedBall (0:ℂ) B := by
    intro p h
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb i p h
  obtain ⟨ψ,μ,hψ,hμ,hl⟩ := empirical_subsequence hp (isCompact_closedBall _ _) hball
  have hmu : Upper (P ∘ ψ) c := fun ε he => hψ.tendsto_atTop.eventually (hm ε he)
  obtain ⟨σ,Λ,hσ,hw,hΛ,hc',hu⟩ := OpenAngle28.compact (hs.comp hψ.tendsto_atTop) hmu
  let φ := ψ ∘ σ
  have hφ : StrictMono φ := hψ.comp hσ
  have hP : Upper (P ∘ φ) c := fun ε he => hφ.tendsto_atTop.eventually (hm ε he)
  have he : EmpiricalLimit (P ∘ φ) μ := fun f hf => (hl f hf).comp hσ.tendsto_atTop
  exact ⟨φ,μ,Λ,hφ,assembled (fun i => hp (φ i)) (hs.comp hφ.tendsto_atTop)
    (fun i => hg (φ i)) (fun i => hn (φ i)) (fun i => hb (φ i)) (fun i => hf (φ i))
    he hw hu hc' hP hc⟩

theorem choose_cap (hc : c < 2) : ∃ a : ℕ, 2 ≤ a ∧ c < 2 - 4 * (a:ℝ)⁻¹ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4/(2-c))
  refine ⟨n+2,by omega,?_⟩
  have h₀ : 4 / (2-c) < ((n+2:ℕ):ℝ) := by push_cast; linarith
  have h₁ := (div_lt_iff₀ (by linarith : 0 < 2-c)).mp h₀
  have h₂ : 4 * ((n+2:ℕ):ℝ)⁻¹ < 2-c := by
    rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith
  linarith

theorem extract (hg : ∀ i, General (P i)) (hs : Tendsto (fun i => (P i).card) atTop atTop)
    (hf : ∀ᶠ i in atTop, ¬ Chief (P i) 2) (hm : Upper P c) (hc : c < 2)
    {a : ℕ} (ha : 2 ≤ a) (ha' : c < 2 - 4 * (a:ℝ)⁻¹) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (μ Λ : Measure ℂ), StrictMono φ ∧
      Limit (moved P φ F) μ Λ (33*(a:ℝ)^2) c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hs.eventually (eventually_gt_atTop 2)).and
    (hf.and (hm _ (sub_pos.mpr ha'))))
  let ψ := fun i : ℕ => N+i
  have hψ : StrictMono ψ := fun i j h => Nat.add_lt_add_left h N
  have hstep (i : ℕ) := hN (ψ i) (Nat.le_add_right N i)
  choose G hr hi using fun i => plane_normalization (hg (ψ i)) (hstep i).1
  let Q := moved P ψ G
  have hp (i : ℕ) : (Q i).Nonempty := by
    rw [← card_pos, show Q i = moved P ψ G i from rfl,moved_card]
    exact lt_trans (by decide) (hstep i).1
  have hq : Upper Q c := by
    intro ε he
    simp_rw [Q,moved_card,moved_lines]
    exact hψ.tendsto_atTop.eventually (hm ε he)
  have hb (i) : ∀ p ∈ Q i, ‖p‖ ≤ 33*(a:ℝ)^2 := by
    refine radius (hr i).gen (hi i) ha ?_
    unfold Q
    rw [moved_card,moved_lines]
    simpa only [add_sub_cancel] using (hstep i).2.2
  have hh (i) : ¬ Chief (Q i) 2 :=
    fun h => (hstep i).2.1 (ViewPencils.pull_chief (G i) h)
  obtain ⟨σ,μ,Λ,hσ,hl⟩ := normalized hp (moved_size G hψ hs) hr hi hb hh hq hc
  exact ⟨ψ ∘ σ,G ∘ σ,μ,Λ,hψ.comp hσ,hl⟩

end Directions.BandGap.Escape28
