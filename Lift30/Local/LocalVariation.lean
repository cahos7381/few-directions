module

public import Lift30.Local.LocalProduct
public import Lift30.Local.LocalTight
/-!
# Uniformly continuous bounded tests of normalized increments

This transfers slow variation to a single axis as well as to a family
of tests indexed by the other particle. Neither a Lipschitz modulus nor
a bound on unscaled displacements is required.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι X : Type*} [MetricSpace X] {l : Filter ι} {R : ℕ}
    {N : ι → ℕ} {D : ι → ℝ} {g : ℤ → ℝ}

theorem axisMean_nonneg {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i) (R M : ℕ) :
    0 ≤ axisMean R M f :=
  div_nonneg (Finset.sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

theorem axisMean_mono {f h : ℤ → ℝ} (hf : ∀ i, f i ≤ h i) (R M : ℕ) :
    axisMean R M f ≤ axisMean R M h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hf i) (Nat.cast_nonneg _)

theorem axisMean_affine (R : ℕ) {M : ℕ} (hM : 0 < M) {f h : ℤ → ℝ} {A B : ℝ}
    (ha : 0 ≤ A) (hf : ∀ i, f i ≤ A+B*h i) :
    axisMean R M f ≤ (2*R+1)*A + B*axisMean R M h := by
  apply le_trans (axisMean_mono hf R M)
  unfold axisMean
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,add_div,
    mul_div_assoc B,← div_mul_eq_mul_div]
  exact add_le_add (mul_le_mul_of_nonneg_right (intWindow_ratio _ hM) ha) le_rfl

theorem SlowFamily.of_control {q : ι → ℤ → ℤ → X} {ψ : X → ℝ} {B : ℝ}
    (hc : UniformContinuous ψ) (hb : 0 < B) (hψ : ∀ x, |ψ x| ≤ B)
    (ht : Tendsto N l atTop) (hd : Tendsto D l atTop) (hg : MeanTight l N R g)
    (hq : ∀ᶠ n in l, ∀ i j, dist (q n (i+1) j) (q n i j) ≤
      max (1/(N n:ℝ)) (|g i|/D n)) :
    SlowFamily l N R (fun n i j => ψ (q n i j)) := by
  let Δ (n : ι) (i j : ℤ) := |ψ (q n (i+1) j)-ψ (q n i j)|
  have hΔ (n : ι) (i j : ℤ) : Δ n i j ≤ B+B :=
    (abs_sub _ _).trans (add_le_add (hψ _) (hψ _))
  let u (n : ι) (i : ℤ) := ⨆ j, Δ n i j
  have hu (n : ι) (i j : ℤ) : Δ n i j ≤ u n i :=
    le_ciSup (f := Δ n i) ⟨B+B,by
      rintro _ ⟨t,rfl⟩
      exact hΔ _ _ _⟩ j
  refine ⟨⟨B,hb,Eventually.of_forall fun _ _ _ => hψ _⟩,
    ⟨u,Eventually.of_forall hu,?_⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := (ε/2)/(2*R+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp hc η hη
  have ht' : Tendsto (fun n => (N n:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp ht
  have hs := hg.clipped_zero (hd.const_mul_atTop hδ)
  have he := hs.const_mul (B+B)
  rw [mul_zero] at he
  filter_upwards [hq,ht.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_gt_atTop 0),
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht').eventually_lt_const hδ,
    he.eventually_lt_const (half_pos hε)] with n hn hN hD hx hy
  have hpoint (i : ℤ) : u n i ≤ η+(B+B)*clippedSize g (δ*D n) i := by
    apply ciSup_le
    intro j
    rcases lt_or_ge (|g i|/D n) δ with h|h
    · have hsmall := hmod ((hn i j).trans_lt (max_lt hx h))
      rw [Real.dist_eq] at hsmall
      exact hsmall.le.trans (le_add_of_nonneg_right
        (mul_nonneg (add_nonneg hb.le hb.le) (clipped_nonneg _ (by positivity) _)))
    have hlarge : 1 ≤ |g i|/(δ*D n) :=
      (one_le_div₀ (by positivity)).mpr ((le_div_iff₀ hD).mp h)
    rw [clippedSize,min_eq_left hlarge,mul_one]
    exact (hΔ _ _ _).trans (le_add_of_nonneg_left hη.le)
  have hzero := axisMean_nonneg (f := u n)
    (fun i => (abs_nonneg _).trans (hu n i 0)) R (N n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hzero]
  apply lt_of_le_of_lt (axisMean_affine R hN hη.le hpoint)
  rw [show (2*(R:ℝ)+1)*η = ε/2 from mul_div_cancel₀ _ (by positivity)]
  linarith only [hy]

theorem SlowFamily.slice {w : ι → ℤ → ℤ → ℝ} (hw : SlowFamily l N R w) (j : ℤ) :
    SlowWeight l N R (fun n i => w n i j) := by
  obtain ⟨B,hB,hb⟩ := hw.bounded
  obtain ⟨u,hu,he⟩ := hw.variation
  refine ⟨⟨B,hB,hb.mono fun n hn i => hn i j⟩,
    squeeze_zero' (Eventually.of_forall fun n => axisMean_nonneg (fun _ => abs_nonneg _) _ _) ?_ he⟩
  filter_upwards [hu] with n hn
  exact axisMean_mono (fun i => hn i j) _ _

theorem SlowWeight.of_control {q : ι → ℤ → X} {ψ : X → ℝ} {B : ℝ}
    (hc : UniformContinuous ψ) (hb : 0 < B) (hψ : ∀ x, |ψ x| ≤ B)
    (ht : Tendsto N l atTop) (hd : Tendsto D l atTop) (hg : MeanTight l N R g)
    (hq : ∀ᶠ n in l, ∀ i, dist (q n (i+1)) (q n i) ≤
      max (1/(N n:ℝ)) (|g i|/D n)) :
    SlowWeight l N R (fun n i => ψ (q n i)) :=
  (SlowFamily.of_control (q := fun n i _ => q n i) hc hb hψ ht hd hg
    (hq.mono fun _ hn i _ => hn i)).slice 0

end Directions.BandGap.Lift
