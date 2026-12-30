module

public import Lift30.Flows.RowBlocks

/-! # Spatial scaling of both sides of a ranked row -/

@[expose] public section
noncomputable section
namespace Lift30.Row
open Filter Topology Finset MeasureTheory

def axis (m : ℕ) := Icc (-(m:ℤ)) (m:ℤ)

theorem sum_axis (m : ℕ) (g : ℤ → ℝ) :
    (∑ i ∈ axis m, g i) =
      (∑ k ∈ range m, g (-(k:ℤ)-1)) + (∑ k ∈ range m, g k) + g m := by
  have h₁ : (∑ k ∈ range m, g (-(k:ℤ)-1)) = ∑ i ∈ Ico (-(m:ℤ)) 0, g i := by
    apply sum_bij' (fun (k : ℕ) _ => -(k:ℤ)-1) (fun i _ => (-i-1).toNat)
    all_goals intros; simp only [mem_range,mem_Ico] at *
    all_goals omega
  have h₂ : (∑ k ∈ range m, g k) = ∑ i ∈ Ico 0 (m:ℤ), g i := by
    apply sum_bij' (fun (k : ℕ) _ => (k:ℤ)) (fun i _ => i.toNat)
    all_goals intros; simp only [mem_range,mem_Ico] at *
    all_goals omega
  have hd : Disjoint (Ico (-(m:ℤ)) 0) (Ico 0 (m:ℤ)) := by
    simp only [disjoint_left,mem_Ico]
    omega
  have hu : axis m = insert (m:ℤ) (Ico (-(m:ℤ)) 0 ∪ Ico 0 (m:ℤ)) := by
    ext i
    simp only [axis,mem_Icc,mem_insert,mem_union,mem_Ico]
    omega
  have hm : (m:ℤ) ∉ Ico (-(m:ℤ)) 0 ∪ Ico 0 (m:ℤ) := by
    simp only [mem_union,mem_Ico]
    omega
  rw [h₁,h₂,hu,sum_insert hm,sum_union hd,add_comm]

def PositionLaw (A : ℕ) (N : ℕ → ℕ) (x : ℕ → ℤ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i ∈ axis (A*N n),
    |x n i-(i:ℝ)/(N n:ℝ)| ≤ ε

variable {A : ℕ} {N : ℕ → ℕ} {x : ℕ → ℤ → ℝ}

theorem PositionLaw.forward (hx : PositionLaw A N x) :
    MeshApprox A N (fun n i => x n i) := by
  intro ε hε
  filter_upwards [hx ε hε] with n hn
  intro i hi
  have hi' : (i:ℤ) ∈ axis (A*N n) := by
    simp only [axis,mem_range,mem_Icc] at *
    omega
  simpa only [mesh,Int.cast_natCast] using hn i hi'

theorem PositionLaw.reverse (hx : PositionLaw A N x) (hN : Tendsto N atTop atTop) :
    MeshApprox A N (fun n i => -x n (-(i:ℤ)-1)) := by
  intro ε hε
  have hε' := half_pos hε
  filter_upwards [hx _ hε',hN.eventually
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const hε')] with n hn hstep
  intro i hi
  have hi' : -(i:ℤ)-1 ∈ axis (A*N n) := by
    simp only [axis,mem_range,mem_Icc] at *
    omega
  have hd := hn _ hi'
  rw [Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one,sub_div,neg_div] at hd
  have h₀ : 0 ≤ 1/(N n:ℝ) := by positivity
  obtain ⟨h1,h2⟩ := abs_le.mp hd
  change 1/(N n:ℝ) < ε/2 at hstep
  unfold mesh
  rw [abs_le]
  constructor <;> linarith

variable {K : Type*} [MetricSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {v : ℕ → ℤ → K} {ν : Measure K} [IsProbabilityMeasure ν]

omit [MeasurableSpace K] [BorelSpace K] in
theorem PositionLaw.endpoint (hx : PositionLaw A N x) (hN : Tendsto N atTop atTop)
    (v : ℕ → ℤ → K) (f : C(ℝ × K,ℝ)) :
    Tendsto (fun n => f (x n (A*N n:ℕ),v n (A*N n:ℕ))/(N n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(-1:ℝ)) (b:=(A:ℝ)+1)).prod
    (isCompact_univ (X:=K))).exists_bound_of_continuousOn f.continuous.continuousOn
  have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hN
  have hc := (tendsto_const_nhds (x:=C)).mul ht
  rw [mul_zero] at hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hx 1 (by norm_num), hN.eventually (eventually_gt_atTop 0),
    hc.eventually_lt_const hε] with n hn hpos hsmall
  have hi := hn (A*N n:ℕ) (by simp only [axis,mem_Icc]; omega)
  rw [Int.cast_natCast,← mesh,mesh_end hpos] at hi
  obtain ⟨hl,hu⟩ := abs_le.mp hi
  have hA : (0:ℝ) ≤ A := by positivity
  have hb := hC (x n (A*N n:ℕ),v n (A*N n:ℕ))
    ⟨⟨by dsimp only; linarith,by dsimp only; linarith⟩,Set.mem_univ _⟩
  rw [Real.norm_eq_abs] at hb
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (N n) : 0 ≤ (N n:ℝ))]
  apply (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)).trans_lt
  simpa only [Function.comp_apply,mul_one_div] using hsmall

def TwoSidedLaw (A : ℕ) (N : ℕ → ℕ) (v : ℕ → ℤ → K) (ν : Measure K) : Prop :=
  PrefixLaw A N (fun n i => v n i) ν ∧ PrefixLaw A N (fun n i => v n (-(i:ℤ)-1)) ν

theorem TwoSidedLaw.product (hv : TwoSidedLaw A N v ν) (hN : Tendsto N atTop atTop)
    (hx : PositionLaw A N x) (f : C(ℝ × K,ℝ)) :
    Tendsto (fun n => (∑ i ∈ axis (A*N n), f (x n i,v n i))/(N n:ℝ)) atTop
      (𝓝 (∫ z, f z ∂((volume.restrict (Set.Icc (-(A:ℝ)) A)).prod ν))) := by
  let g : C(ℝ × K,ℝ) := ⟨fun z => f (-z.1,z.2),by fun_prop⟩
  have hneg := hv.2.near_mesh hN (hx.reverse hN) g
  have hpos := hv.1.near_mesh hN hx.forward f
  have ht := (hneg.add hpos).add (hx.endpoint hN v f)
  have he : (∫ x in (0:ℝ)..(A:ℝ), sectionAverage ν g x)
      = ∫ x in (-(A:ℝ))..(0:ℝ), sectionAverage ν f x := by
    change (∫ x in (0:ℝ)..(A:ℝ), sectionAverage ν f (-x)) = _
    simpa only [neg_zero] using
      intervalIntegral.integral_comp_neg (a:=0) (b:=A) (sectionAverage ν f)
  have hA : -(A:ℝ) ≤ (A:ℝ) := neg_le_self (by positivity)
  rw [product_integral ν f hA]
  rw [he,add_zero,intervalIntegral.integral_add_adjacent_intervals
    ((section_cont ν f).intervalIntegrable _ _) ((section_cont ν f).intervalIntegrable _ _)] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [sum_axis,add_div,add_div]
  simp only [g,ContinuousMap.coe_mk,neg_neg]

theorem TwoSidedLaw.project (hv : TwoSidedLaw A N v ν) (hN : Tendsto N atTop atTop)
    (hx : PositionLaw A N x) (p : C(K,ℝ)) (f : C(ℝ × ℝ,ℝ)) :
    Tendsto (fun n => (∑ i ∈ axis (A*N n), f (x n i,p (v n i)))/(N n:ℝ)) atTop
      (𝓝 (∫ z, f z ∂((volume.restrict (Set.Icc (-(A:ℝ)) A)).prod (ν.map p)))) := by
  let g : C(ℝ × K,ℝ) := ⟨fun z => f (z.1,p z.2),by fun_prop⟩
  let vol := volume.restrict (Set.Icc (-(A:ℝ)) A)
  have he := Measure.map_prod_map vol ν measurable_id p.continuous.measurable
  rw [Measure.map_id] at he
  rw [he,integral_map (measurable_id.prodMap p.continuous.measurable).aemeasurable
    f.continuous.aestronglyMeasurable]
  exact hv.product hN hx g

end Lift30.Row
