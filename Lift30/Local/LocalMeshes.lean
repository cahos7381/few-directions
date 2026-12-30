module

public import Lift30.Local.LocalMeshLimit
/-!
# The rank-line and initial-pair meshes
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

def rankIndex (M : ℕ) (x : ℝ) : ℤ := ⌈x*M⌉-1

theorem rankIndex_iff {M : ℕ} (hm : 0 < M) (x : ℝ) (i : ℤ) :
    rankIndex M x = i ↔ x ∈ Ioc ((i:ℝ)/M) (((i:ℝ)+1)/M) := by
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  rw [rankIndex,sub_eq_iff_eq_add,Int.ceil_eq_iff,Int.cast_add,Int.cast_one,
    add_sub_cancel_right,mem_Ioc,div_lt_iff₀ hp,le_div_iff₀ hp]

theorem rankIndex_fiber {M : ℕ} (hm : 0 < M) (i : ℤ) :
    rankIndex M ⁻¹' {i} = Ioc ((i:ℝ)/M) (((i:ℝ)+1)/M) :=
  Set.ext fun x => rankIndex_iff hm x i

theorem rankIndex_volume {M : ℕ} (hm : 0 < M) (i : ℤ) :
    volume.real (rankIndex M ⁻¹' {i}) = 1/(M:ℝ) := by
  rw [rankIndex_fiber hm,Real.volume_real_Ioc,← sub_div,add_sub_cancel_left,
    max_eq_left (by positivity)]

theorem rankIndex_near {M : ℕ} (hm : 0 < M) (x : ℝ) :
    dist ((rankIndex M x:ℝ)/M) x ≤ 1/(M:ℝ) := by
  have hx := (rankIndex_iff hm x (rankIndex M x)).mp rfl
  rw [mem_Ioc,add_div] at hx
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
  linarith only [hx.2]

def lineMesh : RankMesh (volume : Measure ℝ) ℤ where
  site M i := (i:ℝ)/M
  index := rankIndex
  window M := intWindow M M
  denominator M := M
  fibers M hm i := by
    refine ⟨?_,?_,rankIndex_volume hm i⟩
    · rw [rankIndex_fiber hm]
      exact measurableSet_Ioc
    rw [rankIndex_fiber hm,Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  near _ hm := rankIndex_near hm
  exhaustive K hK := by
    obtain ⟨R,hR⟩ := hK.bddAbove_image continuous_abs.continuousOn
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop R)] with M hm hh
    intro i hi
    exact intWindow_mem.mpr (abs_le_of_normalized hm ((hR (mem_image_of_mem _ hi)).trans hh))

def planeIndex (M : ℕ) (x : ℝ × ℝ) : ℤ × ℤ := (rankIndex M x.1,rankIndex M x.2)

theorem planeIndex_fiber (M : ℕ) (p : ℤ × ℤ) :
    planeIndex M ⁻¹' {p} = (rankIndex M ⁻¹' {p.1}) ×ˢ (rankIndex M ⁻¹' {p.2}) := by
  ext x
  simp only [mem_preimage,mem_singleton_iff,planeIndex,mem_prod,Prod.ext_iff]

def planeMesh : RankMesh rankPlane (ℤ × ℤ) where
  site M p := ((p.1:ℝ)/M,(p.2:ℝ)/M)
  index := planeIndex
  window := largeSquare
  denominator M := (M:ℝ)^2
  fibers M hm p := by
    rw [planeIndex_fiber]
    refine ⟨?_,?_,?_⟩
    · rw [rankIndex_fiber hm,rankIndex_fiber hm]
      exact measurableSet_Ioc.prod measurableSet_Ioc
    · rw [rankPlane,Measure.prod_prod,rankIndex_fiber hm,rankIndex_fiber hm,
        Real.volume_Ioc,Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [rankPlane,measureReal_prod_prod,rankIndex_volume hm,rankIndex_volume hm]
    ring
  near M hm x := by
    rw [Prod.dist_eq]
    exact max_le (rankIndex_near hm x.1) (rankIndex_near hm x.2)
  exhaustive K hK := by
    filter_upwards [lineMesh.exhaustive _ (hK.image continuous_fst),
      lineMesh.exhaustive _ (hK.image continuous_snd)] with M h₁ h₂
    intro p hp
    exact Finset.mem_product.mpr ⟨h₁ _ (mem_image_of_mem Prod.fst hp),
      h₂ _ (mem_image_of_mem Prod.snd hp)⟩

end Directions.BandGap.Lift
