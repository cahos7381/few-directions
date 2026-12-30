module

public import Lift30.Flows.RowIntegral

/-! # Uniform prefix estimates imply continuous tests on a ranked row -/

@[expose] public section
noncomputable section
namespace Lift30.Row
open Filter Topology Finset MeasureTheory

def cut (m N j : ℕ) := ⌈mesh m j * N⌉₊

theorem cut_mono {m : ℕ} (hm : 0 < m) (N : ℕ) : Monotone (cut m N) := by
  intro i j hij
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (mesh_mono hm hij) (Nat.cast_nonneg _))

theorem cut_end {m : ℕ} (hm : 0 < m) (A N : ℕ) : cut m N (A*m) = A*N := by
  rw [cut,mesh_end hm,← Nat.cast_mul,Nat.ceil_natCast]

theorem mesh_near_cut {m N i j : ℕ} (hN : 0 < N)
    (hi : i ∈ Ico (cut m N j) (cut m N (j+1))) :
    dist (mesh N i) (mesh m j) < 1/(m:ℝ) := by
  obtain ⟨hL,hR⟩ := mem_Ico.mp hi
  have h0 : (0:ℝ) < N := by positivity
  have h1 : mesh m j ≤ mesh N i := (le_div_iff₀ h0).mpr (Nat.ceil_le.mp hL)
  have h2 : mesh N i < mesh m (j+1) := (div_lt_iff₀ h0).mpr (Nat.lt_ceil.mp hR)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h1),← mesh_step m j]
  exact sub_lt_sub_right h2 _

theorem sum_blocks {m : ℕ} (hm : 0 < m) (A N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (A*m), ∑ i ∈ Ico (cut m N j) (cut m N (j+1)), f i)
      = ∑ i ∈ range (A*N), f i := by
  simp_rw [fun j => sum_Ico_eq_sub f (cut_mono hm N (Nat.le_succ j))]
  rw [sum_range_sub (fun j => ∑ i ∈ range (cut m N j), f i),cut_end hm]
  simp [cut,mesh]

theorem block_estimate {A m N : ℕ} (hm : 0 < m) {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}
    {α δ : ℝ}
    (hpre : ∀ j ∈ range (A*m), ∀ L ≤ A*N, |∑ i ∈ range L, g j i| ≤ α*N)
    (hne : ∀ j ∈ range (A*m), ∀ i ∈ Ico (cut m N j) (cut m N (j+1)),
      |f i - g j i| ≤ δ) :
    |∑ i ∈ range (A*N), f i| ≤ ((A:ℝ)*m*(2*α)+A*δ)*N := by
  have hblock : ∀ j ∈ range (A*m),
      |∑ i ∈ Ico (cut m N j) (cut m N (j+1)), f i|
      ≤ (2*α*N) + ∑ _i ∈ Ico (cut m N j) (cut m N (j+1)), δ := by
    intro j hj
    have hj₁ := show j+1 ≤ A*m from mem_range.mp hj
    have hl := hpre j hj _ ((cut_mono hm N (mem_range.mp hj).le).trans_eq (cut_end hm A N))
    have hr := hpre j hj _ ((cut_mono hm N hj₁).trans_eq (cut_end hm A N))
    let U := Ico (cut m N j) (cut m N (j+1))
    have h1 : |∑ i ∈ U, g j i| ≤ 2*α*N := by
      rw [sum_Ico_eq_sub _ (cut_mono hm N (Nat.le_succ j))]
      exact (abs_sub _ _).trans (by linarith)
    have h2 : |(∑ i ∈ U, f i)-(∑ i ∈ U, g j i)| ≤ ∑ _i ∈ U, δ := by
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hne j hj))
    have hu := abs_add_le (∑ i ∈ U, g j i) ((∑ i ∈ U, f i)-(∑ i ∈ U, g j i))
    rw [add_sub_cancel] at hu
    exact hu.trans (add_le_add h1 h2)
  rw [← sum_blocks hm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hblock).trans
  rw [sum_add_distrib,sum_blocks hm A N (fun _ => δ)]
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K]

def PrefixLaw (A : ℕ) (N : ℕ → ℕ) (v : ℕ → ℕ → K) (ν : Measure K) : Prop :=
  ∀ g : C(K,ℝ), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ L ≤ A*N n,
    |(∑ i ∈ range L, g (v n i)) - L*(∫ y, g y ∂ν)| ≤ ε*N n

variable {A : ℕ} {N : ℕ → ℕ} {v : ℕ → ℕ → K} {ν : Measure K}

theorem PrefixLaw.centered (hv : PrefixLaw A N v ν) (hN : Tendsto N atTop atTop)
    (f : C(ℝ × K,ℝ)) (hmean : ∀ x, (∫ y, f (x,y) ∂ν) = 0) :
    Tendsto (fun n => (∑ i ∈ range (A*N n), f (mesh (N n) i,v n i))/(N n:ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(2*((A:ℝ)+1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨r,hr,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=(0:ℝ)) (b:=(A:ℝ))).prod
      (isCompact_univ (X:=K)) |>.uniformContinuousOn_of_continuous f.continuous.continuousOn)
    δ hδ
  obtain ⟨m,hm,hstep⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const hr)).exists
  let α := ε/(4*((A:ℝ)*m+1))
  have hα : 0 < α := by unfold α; positivity
  let g : ℕ → C(K,ℝ) := fun j => ⟨fun y => f (mesh m j,y),by fun_prop⟩
  have hpre : ∀ᶠ n in atTop, ∀ j ∈ range (A*m), ∀ L ≤ A*N n,
      |∑ i ∈ range L, g j (v n i)| ≤ α*N n := by
    rw [Finset.eventually_all]
    intro j _
    filter_upwards [hv (g j) α hα] with n hn
    intro L hL
    have hg : (∫ y, g j y ∂ν) = 0 := hmean _
    simpa only [hg,mul_zero,sub_zero] using hn L hL
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hpre] with n hn hp
  have hne : ∀ j ∈ range (A*m), ∀ i ∈ Ico (cut m (N n) j) (cut m (N n) (j+1)),
      |f (mesh (N n) i,v n i) - g j (v n i)| ≤ δ := by
    intro j hj i hi
    have hu : i ≤ A*N n := (mem_Ico.mp hi).2.le.trans
      ((cut_mono hm _ (show j+1 ≤ A*m from mem_range.mp hj)).trans_eq (cut_end hm A _))
    have hdist : dist (mesh (N n) i,v n i) (mesh m j,v n i) < r := by
      rw [Prod.dist_eq]
      exact max_lt ((mesh_near_cut hn hi).trans hstep) (by simpa using hr)
    rw [← Real.dist_eq]
    exact (hmod _ ⟨mesh_mem hn hu,Set.mem_univ _⟩
      _ ⟨mesh_mem hm (mem_range.mp hj).le,Set.mem_univ _⟩ hdist).le
  have hsum := block_estimate hm hp hne
  have h0 : (0:ℝ) < N n := by positivity
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos h0]
  apply (div_lt_iff₀ h0).mpr
  apply hsum.trans_lt
  apply mul_lt_mul_of_pos_right _ h0
  have hδ' : δ*(2*((A:ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hα' : α*(4*((A:ℝ)*m+1)) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

variable [BorelSpace K] [IsProbabilityMeasure ν]

theorem PrefixLaw.on_mesh (hv : PrefixLaw A N v ν) (hN : Tendsto N atTop atTop)
    (f : C(ℝ × K,ℝ)) :
    Tendsto (fun n => (∑ i ∈ range (A*N n), f (mesh (N n) i,v n i))/(N n:ℝ))
      atTop (𝓝 (∫ x in (0:ℝ)..(A:ℝ), sectionAverage ν f x)) := by
  let g : C(ℝ × K,ℝ) := ⟨fun z => f z - sectionAverage ν f z.1,
    f.continuous.sub ((section_cont ν f).comp continuous_fst)⟩
  have hm : ∀ x, (∫ y, g (x,y) ∂ν) = 0 := by
    intro x
    have hf : Continuous (fun y : K => f (x,y)) := by fun_prop
    change (∫ y, f (x,y)-sectionAverage ν f x ∂ν) = 0
    rw [integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _),integral_const]
    simp [sectionAverage]
  have ht := (hv.centered hN g hm).add
    ((grid_tendsto _ (section_cont ν f) A).comp hN)
  rw [zero_add] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro n
  simp only [g,ContinuousMap.coe_mk,Function.comp_apply,sum_sub_distrib,
    sub_div,sub_add_cancel]

def MeshApprox (A : ℕ) (N : ℕ → ℕ) (x : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i ∈ range (A*N n), |x n i-mesh (N n) i| ≤ ε

theorem PrefixLaw.near_mesh (hv : PrefixLaw A N v ν) (hN : Tendsto N atTop atTop)
    {x : ℕ → ℕ → ℝ} (hx : MeshApprox A N x) (f : C(ℝ × K,ℝ)) :
    Tendsto (fun n => (∑ i ∈ range (A*N n), f (x n i,v n i))/(N n:ℝ))
      atTop (𝓝 (∫ x in (0:ℝ)..(A:ℝ), sectionAverage ν f x)) := by
  have ht := hv.on_mesh hN f
  have herr : Tendsto (fun n => (∑ i ∈ range (A*N n),
      (f (x n i,v n i)-f (mesh (N n) i,v n i)))/(N n:ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε/((A:ℝ)+1)
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨r,hr,hmod⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a:=(-1:ℝ)) (b:=(A:ℝ)+1)).prod
        (isCompact_univ (X:=K)) |>.uniformContinuousOn_of_continuous f.continuous.continuousOn)
      δ hδ
    filter_upwards [hN.eventually (eventually_gt_atTop 0),
      hx (min 1 (r/2)) (by positivity)] with n hn hp
    have hbound : ∀ i ∈ range (A*N n),
        |f (x n i,v n i)-f (mesh (N n) i,v n i)| ≤ δ := by
      intro i hi
      have hi' := mesh_mem hn (mem_range.mp hi).le
      have hf := (hp i hi).trans (min_le_left _ _)
      have hd := (hp i hi).trans (min_le_right _ _)
      have hdist : dist (x n i,v n i) (mesh (N n) i,v n i) < r := by
        rw [Prod.dist_eq]
        exact max_lt (by rw [Real.dist_eq]; exact hd.trans_lt (half_lt_self hr))
          (by simpa using hr)
      obtain ⟨h1,h2⟩ := abs_le.mp hf
      have h3 := hi'.1
      have h4 := hi'.2
      rw [← Real.dist_eq]
      exact (hmod _ ⟨⟨by linarith,by linarith⟩,Set.mem_univ _⟩
        _ ⟨⟨by linarith,by linarith⟩,Set.mem_univ _⟩ hdist).le
    have hsum := sum_le_card_nsmul (range (A*N n)) _ _ hbound
    rw [card_range,nsmul_eq_mul,Nat.cast_mul] at hsum
    have h0 : (0:ℝ) < N n := by positivity
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos h0]
    apply (div_lt_iff₀ h0).mpr
    apply (abs_sum_le_sum_abs _ _).trans_lt
    apply hsum.trans_lt
    rw [mul_right_comm]
    apply mul_lt_mul_of_pos_right _ h0
    have hδ' : δ*((A:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have ht' := herr.add ht
  rw [zero_add] at ht'
  refine ht'.congr' (Eventually.of_forall ?_)
  intro n
  simp only [sum_sub_distrib,sub_div,sub_add_cancel]

end Lift30.Row
