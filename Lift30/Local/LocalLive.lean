module

public import Lift30.Local.LocalWeakSample
/-!
# Positive mass survives on the finite nonzero clock marks

A fixed positive fraction of a rank window in a fixed compact annulus
gives one compact test bounded away from zero along the sequence.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι E Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [CompactSpace Z]
    {l : Filter ι} {N : ι → ℕ} {S : ι → ℤ → Z} {L : ℝ → Measure Z}

theorem AxisLimit.live [l.NeBot] (h : AxisLimit l N S L) (ht : Tendsto N l atTop)
    {U K : Set Z} (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    {R : ℕ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ᶠ n in l, ∃ T : Finset ℤ, T ⊆ intWindow R (N n) ∧ c*N n ≤ T.card ∧
      ∀ i ∈ T, S n i ∈ K) : ¬∀ᵐ t : ℝ, L t U = 0 := by
  let W := Icc (-(R:ℝ)) R ×ˢ K
  let F := (univ : Set ℝ) ×ˢ Uᶜ
  have hw : IsCompact W := isCompact_Icc.prod hk
  have hf : IsClosed F := isClosed_univ.prod hu.isClosed_compl
  have hdis : Disjoint W F :=
    disjoint_left.mpr (fun _ hp hq => hq.2 (hku hp.2))
  obtain ⟨ψ,h₁,h₀,hs,hψ⟩ := exists_continuous_one_zero_of_isCompact hw hf hdis
  have he := h ψ ψ.continuous hs (fun u => (hψ u).1)
  have hpos : ENNReal.ofReal c ≤ ∫⁻ t, ∫⁻ z, ENNReal.ofReal (ψ (t,z)) ∂L t := by
    apply ge_of_tendsto he
    filter_upwards [ha,ht.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_ge_atTop R)] with n hn hp hR
    obtain ⟨T,hsub,hcard,hm⟩ := hn
    have hp' : 0 < (N n:ℝ) := Nat.cast_pos.mpr hp
    have ht' : T ⊆ intWindow (N n) (N n) := by
      intro i hi
      exact intWindow_mem.mpr ((intWindow_mem.mp (hsub hi)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) hp'.le))
    have he' (i : ℤ) (hi : i ∈ T) : ψ ((i:ℝ)/N n,S n i) = 1 := by
      apply h₁
      refine ⟨abs_le.mp ?_,hm i hi⟩
      rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
      exact intWindow_mem.mp (hsub hi)
    apply ENNReal.ofReal_le_ofReal
    rw [axisSum,axisMean,le_div_iff₀ hp']
    apply hcard.trans
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg ht'
      (fun i _ _ => (hψ ((i:ℝ)/N n,S n i)).1))
    rw [Finset.sum_congr rfl he',Finset.sum_const,nsmul_eq_mul,mul_one]
  intro hn
  have hz : (∫⁻ t, ∫⁻ z, ENNReal.ofReal (ψ (t,z)) ∂L t) = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [hn] with t hnull
    have hnot : ∀ᵐ z ∂L t, z ∉ U := by
      rw [ae_iff]
      simpa only [not_not,ofPred_mem_eq] using hnull
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [hnot] with z hz
    have he' : ψ (t,z) = 0 := h₀ (show (t,z) ∈ F from ⟨mem_univ _,hz⟩)
    rw [he',ENNReal.ofReal_zero]
  rw [hz] at hpos
  exact (ENNReal.ofReal_pos.mpr hc).not_ge hpos

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def ClockAnnulus (l : Filter ι) (N : ι → ℕ) (D : ι → ℝ) (S : ℤ → E) : Prop :=
  ∃ (R : ℕ) (C c : ℝ), 0 < c ∧ ∀ᶠ n in l,
    ∃ T : Finset ℤ, T ⊆ intWindow R (N n) ∧ c*N n ≤ T.card ∧
      ∀ i ∈ T, D n ≤ ‖S i‖ ∧ ‖S i‖ ≤ C*D n

variable {D : ι → ℝ} {A : ℤ → E}

omit [NormedSpace ℝ E] in
theorem ClockAnnulus.comp {κ : Type*} {l' : Filter κ} {s : κ → ι}
    (h : ClockAnnulus l N D A) (hs : Tendsto s l' l) : ClockAnnulus l' (N ∘ s) (D ∘ s) A := by
  obtain ⟨R,C,c,hc,ha⟩ := h
  exact ⟨R,C,c,hc,hs.eventually ha⟩

theorem ClockAnnulus.live [l.NeBot] [ProperSpace E] (h : ClockAnnulus l N D A)
    (ht : Tendsto N l atTop) (hd : Tendsto D l atTop)
    {η : E → Z} (hη : Continuous η) {H : Z → ℝ} (hu : IsOpen {z | 0 < H z})
    (hp : ∀ x : E, x ≠ 0 → 0 < H (η x))
    (he : AxisLimit l N (clockSample η D A) L) :
    ¬∀ᵐ t : ℝ, L t {z | 0 < H z} = 0 := by
  obtain ⟨R,C,c,hc,ha⟩ := h
  let K := {x : E | 1 ≤ ‖x‖} ∩ Metric.closedBall (0:E) C
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  refine he.live ht hu (hk.image hη) ?_ (R := R) hc ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact hp x (norm_pos_iff.mp (zero_lt_one.trans_le hx.1))
  filter_upwards [ha,hd.eventually (eventually_gt_atTop 0)] with n hn hD
  obtain ⟨T,hsub,hcard,hm⟩ := hn
  refine ⟨T,hsub,hcard,fun i hi => ⟨(D n)⁻¹ • A i,?_,rfl⟩⟩
  obtain ⟨h₁,h₂⟩ := hm i hi
  have he' : ‖(D n)⁻¹ • A i‖ = ‖A i‖/D n := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hD,div_eq_inv_mul]
  simp only [K,mem_inter_iff,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,he']
  exact ⟨(one_le_div₀ hD).mpr h₁,(div_le_iff₀ hD).mpr h₂⟩

end Directions.BandGap.Lift
