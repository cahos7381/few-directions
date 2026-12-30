module

public import Lift30.Local.LocalApprox
/-!
# From countably many particle mark products to arbitrary compact tests

The auxiliary variables can include both rank coordinates and a scaled
vertical mark. Their empirical law is only needed after the particle
marks have been integrated out.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

theorem squareMean_abs_bound {M : ℕ} (hM : 0 < M) (R : ℕ)
    {f : ℤ → ℤ → ℝ} {B : ℝ} (hb : 0 ≤ B) (hf : ∀ i j, |f i j| ≤ B) :
    |squareMean R M f| ≤ (2*R+1)^2*B := by
  rw [squareMean_axis,sq,mul_assoc]
  exact axisMean_abs_bound hM R (by positivity) (fun i => axisMean_abs_bound hM R hb (hf i))

theorem squareMean_sum {I : Type*} (R M : ℕ) (J : Finset I) (f : I → ℤ → ℤ → ℝ) :
    squareMean R M (fun i j => ∑ p ∈ J, f p i j) =
      ∑ p ∈ J, squareMean R M (f p) := by
  unfold squareMean
  rw [Finset.sum_comm,Finset.sum_div]

variable {ι U X : Type*} [MetricSpace U] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace (X × X)]
    {c : ℕ → X} {ν : Measure (X × X)} [IsFiniteMeasure ν]
    {l : Filter ι} {N : ι → ℕ} {R : ℕ} {u : ι → ℤ → ℤ → U}
    {m : ℤ → ℤ → X × X} {a : ℤ → ℤ → ℝ} {G : U × (X × X) → ℝ}

def HatCancellation (c : ℕ → X) (ν : Measure (X × X)) (l : Filter ι) (N : ι → ℕ)
    (R : ℕ) (u : ι → ℤ → ℤ → U) (m : ℤ → ℤ → X × X) (a : ℤ → ℤ → ℝ) : Prop :=
  ∀ n p, ∀ ψ : U → ℝ, Continuous ψ → HasCompactSupport ψ →
    Tendsto (fun k => squareMean R (N k) (fun i j =>
      ψ (u k i j)*(a i j*pairHat c n p (m i j)))-
      (∫ x, pairHat c n p x ∂ν)*squareMean R (N k) (fun i j => ψ (u k i j))) l (𝓝 0)

def markGap (ν : Measure (X × X)) (G : U × (X × X) → ℝ)
    (u : ℤ → ℤ → U) (m : ℤ → ℤ → X × X) (a : ℤ → ℤ → ℝ)
    (i j : ℤ) : ℝ :=
  a i j*G (u i j,m i j)-markIntegral ν G (u i j)

theorem HatCancellation.approx (h : HatCancellation c ν l N R u m a)
    (hg : Continuous G) (hk : HasCompactSupport G) (n t : ℕ) :
    Tendsto (fun k => squareMean R (N k) (markGap ν (hatApprox c n t G) (u k) m a)) l (𝓝 0) := by
  let ψ (p : ℕ × ℕ) (z : U) := G (z,(c p.1,c p.2))
  have he := tendsto_finsetSum (a := fun _ => (0:ℝ)) (hatSquare t)
    (fun p _ => h n p (ψ p) (hg.comp (continuous_id.prodMk continuous_const))
      (compact_test_section hk _))
  rw [Finset.sum_const_zero] at he
  refine he.congr' (Eventually.of_forall fun k => ?_)
  let q (p : ℕ × ℕ) (i j : ℤ) :=
    ψ p (u k i j)*(a i j*pairHat c n p (m i j))-
      (∫ x, pairHat c n p x ∂ν)*ψ p (u k i j)
  dsimp only
  simp only [squareMean_const_mul,squareMean_sub]
  rw [← squareMean_sum _ _ _ q]
  apply congrArg (squareMean R (N k))
  funext i j
  rw [markGap,markIntegral_hatApprox,hatApprox,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only [q,ψ]
  ring

theorem markGap_error (hg : Continuous G) (hk : HasCompactSupport G)
    {n t : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ z, |G z-hatApprox c n t G z| ≤ ε)
    (ν : Measure (X × X)) [IsFiniteMeasure ν] (y : ℤ → ℤ → U) (m : ℤ → ℤ → X × X)
    (ha : ∀ i j, |a i j| ≤ 1) (i j : ℤ) :
    |markGap ν G y m a i j-markGap ν (hatApprox c n t G) y m a i j| ≤
      (1+ν.real univ)*ε := by
  have h₁ := he (y i j,m i j)
  have h₂ := markIntegral_error ν hg hk he (y i j)
  unfold markGap
  rw [sub_sub_sub_comm,← mul_sub,add_mul,one_mul,mul_comm (ν.real univ)]
  apply le_trans (abs_sub _ _)
  apply add_le_add _ h₂
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans
    (mul_le_of_le_one_left hε (ha i j))

theorem HatCancellation.compact (h : HatCancellation c ν l N R u m a)
    (hc : DenseRange c) (ht : Tendsto N l atTop) (ha : ∀ i j, |a i j| ≤ 1)
    (hg : Continuous G) (hk : HasCompactSupport G) :
    Tendsto (fun k => squareMean R (N k) (markGap ν G (u k) m a)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := (2*(R:ℝ)+1)^2*(1+ν.real univ)
  have hC : 0 < C := by unfold C; positivity
  let η := (ε/2)/C
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨n,t,he⟩ := hatApprox_uniform hc hg hk hη
  have hh := Metric.tendsto_nhds.mp (h.approx hg hk n t) (ε/2) (half_pos hε)
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hh] with k hN hs
  rw [Real.dist_eq,sub_zero] at hs ⊢
  have hb := squareMean_abs_bound hN R (show 0 ≤ (1+ν.real univ)*η by positivity)
    (markGap_error hg hk hη.le he ν (u k) m ha)
  rw [← squareMean_sub,← mul_assoc,show C*η = ε/2 from mul_div_cancel₀ _ hC.ne'] at hb
  rw [abs_le] at hb
  rw [abs_lt] at hs ⊢
  constructor <;> linarith only [hb,hs]

end Directions.BandGap.Lift
