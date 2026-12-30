module

public import Lift30.Flows.CloudSupport
public import Lift30.Flows.HatBlocks
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Uniform limits of time-dependent spatial moments -/

@[expose] public section
noncomputable section
namespace Lift30

open Filter Topology Finset

variable {I J : Type*} {K : Set MacroPoint}

namespace PairCloud

variable (D : PairCloud I J)

def empirical (n : ℕ) (f : MacroPoint → ℝ) : ℝ :=
  (∑ i ∈ D.window n, f (D.pt n i)) / D.radius n

def reading (φ : ℝ → MacroPoint → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  D.empirical n (φ t)

/-- Weak convergence is needed only through continuous real-valued
functions on a fixed compact set containing every marked finite window. -/
structure MomentData : Prop where
  compact : ∃ A : Set MacroPoint, IsCompact A ∧ ∀ n i, i ∈ D.window n → D.pt n i ∈ A
  count : ∃ C : ℝ, 0 < C ∧ ∀ n, ((D.window n).card:ℝ) ≤ C*D.radius n
  limit : ∀ f : MacroPoint → ℝ, Continuous f →
    ∃ m : ℝ, Tendsto (fun n => D.empirical n f) atTop (𝓝 m)

/-- Neighborhood mass in the actual observed window. -/
def InsideMass (K : Set MacroPoint) : Prop :=
  ∀ p ∈ K, ∀ U ∈ 𝓝 p, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
    ∃ B : Finset I, B ⊆ D.window n ∧ δ*D.radius n ≤ (B.card:ℝ) ∧
      ∀ i ∈ B, D.pt n i ∈ U

theorem lower_of_inside (hi : D.InsideMass K) : D.LowerMass K := by
  intro p hp U hU
  obtain ⟨δ,hδ,h⟩ := hi p hp U hU
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨B,_,hB⟩ := hn
  exact ⟨B,hB⟩

theorem empirical_error {C ε : ℝ} (n : ℕ) (hC : ((D.window n).card:ℝ) ≤ C*D.radius n)
    (hε : 0 ≤ ε) {f g : MacroPoint → ℝ}
    (h : ∀ i ∈ D.window n, |f (D.pt n i)-g (D.pt n i)| ≤ ε) :
    |D.empirical n f-D.empirical n g| ≤ C*ε := by
  unfold empirical
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (D.pos n)]
  apply (div_le_iff₀ (D.pos n)).mpr
  apply (abs_sum_le_sum_abs _ _).trans
  have hs := sum_le_card_nsmul (D.window n) (fun i => |f (D.pt n i)-g (D.pt n i)|) ε h
  rw [nsmul_eq_mul] at hs
  apply hs.trans
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right hC hε

theorem empirical_positive (hi : D.InsideMass K) {p : MacroPoint} (hp : p ∈ K)
    {f : MacroPoint → ℝ} (hc : Continuous f) (hpos : 0 < f p) (hn : ∀ x, 0 ≤ f x)
    {m : ℝ} (ht : Tendsto (fun n => D.empirical n f) atTop (𝓝 m)) : 0 < m := by
  let a := f p/2
  have ha : 0 < a := half_pos hpos
  have hU : {x | a < f x} ∈ 𝓝 p :=
    continuousAt_const.eventually_lt hc.continuousAt (show a < f p by unfold a; linarith)
  obtain ⟨δ,hδ,h⟩ := hi p hp _ hU
  apply (mul_pos hδ ha).trans_le
  apply ge_of_tendsto ht
  filter_upwards [h] with n hn'
  obtain ⟨B,hB,hsize,hval⟩ := hn'
  unfold empirical
  apply (le_div_iff₀ (D.pos n)).mpr
  have hs : (∑ _i ∈ B, a) ≤ ∑ i ∈ B, f (D.pt n i) :=
    sum_le_sum (fun i hi' => le_of_lt (hval i hi'))
  rw [sum_const,nsmul_eq_mul] at hs
  rw [mul_right_comm]
  exact ((mul_le_mul_of_nonneg_right hsize ha.le).trans hs).trans
    (sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => hn _))

theorem reading_cont {φ : ℝ → MacroPoint → ℝ} (hφ : Continuous (Function.uncurry φ))
    (n : ℕ) : Continuous (D.reading φ n) := by
  unfold reading empirical
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  exact hφ.comp (continuous_id.prodMk continuous_const)

theorem reading_limit (hD : D.MomentData)
    {φ : ℝ → MacroPoint → ℝ} (hφ : Continuous (Function.uncurry φ)) :
    ∃ m : ℝ → ℝ, Continuous m ∧
      TendstoLocallyUniformly (D.reading φ) m atTop ∧
      ∀ t, Tendsto (fun n => D.reading φ n t) atTop (𝓝 (m t)) := by
  obtain ⟨A,hA,hpt⟩ := hD.compact
  obtain ⟨C,hC,hcount⟩ := hD.count
  have h₀ : ∀ t, ∃ r, Tendsto (fun n => D.reading φ n t) atTop (𝓝 r) :=
    fun t => hD.limit (φ t) (hφ.comp (continuous_const.prodMk continuous_id))
  choose m hm using h₀
  have hu : TendstoLocallyUniformly (D.reading φ) m atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε t
    let δ := ε/4/C
    have hδ : 0 < δ := by unfold δ; positivity
    let G := fun z : ℝ × MacroPoint => |φ z.1 z.2 - φ t z.2|
    have h₁ : Continuous (φ t) := hφ.comp (continuous_const.prodMk continuous_id)
    have hc : Continuous G := (hφ.sub (h₁.comp continuous_snd)).abs
    have hs : ({t} : Set ℝ) ×ˢ A ⊆ {z | G z < δ} := by
      rintro ⟨s,x⟩ ⟨he,_⟩
      change s = t at he
      simpa [G,he] using hδ
    obtain ⟨U,V,hU,_,ht,hV,hgood⟩ := generalized_tube_lemma isCompact_singleton hA
      (isOpen_lt hc continuous_const) hs
    have hsmall : ∀ n, ∀ s ∈ U, |D.reading φ n s-D.reading φ n t| ≤ ε/4 := by
      intro n s hsu
      have he : C*δ = ε/4 := mul_div_cancel₀ _ hC.ne'
      rw [← he]
      apply D.empirical_error n (hcount n) hδ.le
      intro i hi
      exact le_of_lt (hgood (show (s,D.pt n i) ∈ U ×ˢ V from ⟨hsu,hV (hpt n i hi)⟩))
    refine ⟨U,hU.mem_nhds (ht (Set.mem_singleton _)),?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (hm t) (ε/4) (by positivity)] with n hn
    intro s hsu
    have hs' : |m s-m t| ≤ ε/4 := le_of_tendsto ((hm s).sub (hm t)).abs
      (Eventually.of_forall (fun n => hsmall n s hsu))
    rw [Real.dist_eq] at hn ⊢
    have h₂ := abs_sub_le (m s) (m t) (D.reading φ n s)
    have h₃ := abs_sub_le (m t) (D.reading φ n t) (D.reading φ n s)
    rw [abs_sub_comm (m t) (D.reading φ n t),
      abs_sub_comm (D.reading φ n t) (D.reading φ n s)] at h₃
    linarith only [h₂,h₃,hs',hn,hsmall n s hsu,hε]
  exact ⟨m,hu.continuous (Eventually.of_forall (D.reading_cont hφ)).frequently,hu,hm⟩

end PairCloud

end Lift30
