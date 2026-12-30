module

public import Lift30.Flows.RowOrbit
public import Lift30.Flows.CompactWitness

/-! # Ranked windows supply the unmarked product law for tangent rigidity -/

@[expose] public section
noncomputable section
namespace Lift30
open Filter Topology Finset MeasureTheory Row

variable {I J : Type*} {D : PairCloud I J} {N : ℕ → ℕ}

theorem Row.axis_size (m : ℕ) : ((axis m).card:ℝ) = 2*(m:ℝ)+1 := by
  have he := sum_axis m (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at he
  linarith

/-- A local index chart may depend on the sampled spatial center. -/
structure PairCloud.Ranked (D : PairCloud I J) (N : ℕ → ℕ) where
  index : ℕ → ℤ ↪ I
  radius : ∀ n, D.radius n = N n
  grows : Tendsto N atTop atTop
  window : ∀ n, D.window n = (axis (12*N n)).map (index n)

theorem PairCloud.Ranked.compact (R : D.Ranked N)
    (hb : ∃ K : Set MacroPoint, IsCompact K ∧ ∀ n i, i ∈ D.window n → D.pt n i ∈ K) :
    D.CompactWindows := by
  refine ⟨hb,?_,24,by norm_num,?_⟩
  · intro n
    rw [R.window]
    refine ⟨R.index n 0,mem_map.mpr ⟨0,?_,rfl⟩⟩
    simp only [axis,mem_Icc]
    omega
  · have hh := (tendsto_const_nhds (x:=(24:ℝ))).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp R.grows)
    rw [add_zero] at hh
    refine hh.congr' (Eventually.of_forall ?_)
    intro n
    dsimp only [Function.comp_apply]
    have hp := D.pos n
    rw [R.radius] at hp
    rw [R.radius,R.window,card_map,axis_size,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {ν : Measure K} [IsProbabilityMeasure ν] {v : ℕ → ℤ → K} {x : ℕ → ℤ → ℝ}

theorem PairCloud.Ranked.product (R : D.Ranked N)
    (hv : TwoSidedLaw 12 N v ν) (hx : PositionLaw 12 N x)
    (p : C(K,ℝ))
    (he : ∀ n i, i ∈ axis (12*N n) → projection (D.pt n (R.index n i)) = (x n i,p (v n i))) :
    D.ProductLimit (ν.map p) := by
  intro f _
  have ht := hv.project R.grows hx p f
  norm_num at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro n
  dsimp only [empirical]
  rw [R.radius,R.window,sum_map]
  congr 1
  exact sum_congr rfl (fun i hi => congrArg f (he n i hi).symm)

end Lift30
