/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexMagnitudes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- Consecutive spokes at their two inner and one outer endpoints.
The orientation-free formulation permits reversal. -/
structure SpokeTriple where
  x : ℂ
  y : ℂ
  z : ℂ
  A : Finset ℝ
  B : Finset ℝ
  F : Finset ℝ
  D : Finset ℂ
  T : ℝ
  r : ℝ
  a : ℝ
  scale : 1 ≤ T
  pr : 0 < r
  pa : 0 < a
  eq : z = (-r) • x + a • y
  left : 1 ∈ A
  mid : 1 ∈ B
  right : 1 ∈ F
  lower : ∀ u ∈ A, 1 ≤ u
  upper : ∀ v ∈ F, 1 ≤ v
  center : ∀ b ∈ B, 0 < b ∧ b ≤ 1
  leftGap : ∀ u v : ℝ, 0 < u → 0 < v → code (u • x + v • y) ∈ D →
    ∃ α ∈ A, ∃ b ∈ B, u/v = α/b
  rightGap : ∀ u v : ℝ, 0 < u → 0 < v → code (u • z + v • y) ∈ D →
    ∃ γ ∈ F, ∃ b ∈ B, u/v = γ/b
  leftDiff : ∀ b ∈ B, code (T • (b • y) - x) ∈ D
  rightDiff : ∀ b ∈ B, code (T • (b • y) - z) ∈ D
  cross : ∀ α ∈ A, ∀ γ ∈ F, code (α • x + T • (γ • z)) ∈ D ∧
    code (T • (α • x) + γ • z) ∈ D

namespace SpokeTriple

variable (Q : SpokeTriple)

theorem s0 : 0 < Q.T := zero_lt_one.trans_le Q.scale

def rev : SpokeTriple where
  x := Q.z
  y := Q.y
  z := Q.x
  A := Q.F
  B := Q.B
  F := Q.A
  D := Q.D
  T := Q.T
  r := Q.r⁻¹
  a := Q.a/Q.r
  scale := Q.scale
  pr := inv_pos.mpr Q.pr
  pa := div_pos Q.pa Q.pr
  eq := by
    rw [Q.eq,smul_add,smul_smul,smul_smul,neg_mul_neg,inv_mul_cancel₀ Q.pr.ne',
      one_smul,neg_mul,neg_smul,div_eq_inv_mul]
    abel
  left := Q.right
  mid := Q.mid
  right := Q.left
  lower := Q.upper
  upper := Q.lower
  center := Q.center
  leftGap := Q.rightGap
  rightGap := Q.leftGap
  leftDiff := Q.rightDiff
  rightDiff := Q.leftDiff
  cross := by
    intro γ hγ α hα
    obtain ⟨h,k⟩ := Q.cross _ hα _ hγ
    exact ⟨by rwa [add_comm], by rwa [add_comm]⟩

end SpokeTriple

namespace IndexedSpokes

variable (C : IndexedSpokes) (hs : 3 ≤ C.s) (i : ℤ)

include hs in
theorem two_step : 0 < det (C.p i) (C.p (i+2)) := C.order _ _ (by omega) (by omega)

theorem next_step : 0 < det (C.p (i+1)) (C.p (i+2)) := by
  exact C.order _ _ (by omega) (by have := C.two; omega)

def triple : SpokeTriple where
  x := C.p i
  y := C.M (i+1) • C.p (i+1)
  z := C.p (i+2)
  A := C.A i
  B := C.B (i+1)
  F := C.A (i+2)
  D := C.D
  T := C.T
  r := det (C.p (i+1)) (C.p (i+2)) / det (C.p i) (C.p (i+1))
  a := det (C.p i) (C.p (i+2)) / det (C.p i) (C.p (i+1)) / C.M (i+1)
  scale := C.scale
  pr := div_pos (C.next_step i) (C.adj_pos i)
  pa := div_pos (div_pos (C.two_step hs i) (C.adj_pos i)) (C.M_pos _)
  eq := by
    rw [smul_smul,div_mul_cancel₀ _ (C.M_pos _).ne',← neg_div,← det_swap]
    exact decompose _ _ _ (C.adj_pos i).ne'
  left := C.one i
  mid := C.one_B (i+1)
  right := C.one (i+2)
  lower := C.least i
  upper := C.least (i+2)
  center := fun _ h => ⟨C.B_pos h,C.B_le h⟩
  leftGap := by
    intro u v hu hv hd
    rw [smul_smul] at hd
    obtain ⟨x,hx,y,hy,hxy⟩ := C.gap_ratio i hu (mul_pos hv (C.M_pos _)) hd
    refine ⟨x,hx,y / C.M (i+1),mem_image.mpr ⟨y,hy,rfl⟩,?_⟩
    rw [div_div_eq_mul_div,← div_mul_eq_mul_div,← hxy]
    have := C.M_pos (i+1)
    field_simp
  rightGap := by
    intro u v hu hv hd
    rw [smul_smul,add_comm] at hd
    have e : i+1+1 = i+2 := by omega
    rw [←e] at hd
    obtain ⟨y,hy,z,hz,hyz⟩ := C.gap_ratio (i+1) (mul_pos hv (C.M_pos _)) hu hd
    rw [e] at hz
    refine ⟨z,hz,y / C.M (i+1),mem_image.mpr ⟨y,hy,rfl⟩,?_⟩
    have hr := congrArg Inv.inv hyz
    rw [inv_div,inv_div] at hr
    rw [div_div_eq_mul_div,← div_mul_eq_mul_div,← hr]
    have := C.M_pos (i+1)
    field_simp
  leftDiff := by
    intro b hb
    have hz := (C.oddDir i (i+1) (by omega) (by omega) (by exact ⟨0, by omega⟩)
      1 (C.one _) _ (C.mem_B.mp hb)).2.1
    simpa only [one_smul,smul_smul,mul_assoc] using hz
  rightDiff := by
    intro b hb
    have hz := (C.oddDir (i+1) (i+2) (by omega) (by omega) (by exact ⟨0, by omega⟩)
      _ (C.mem_B.mp hb) 1 (C.one _)).2.2
    rw [code_sub_swap] at hz
    simpa only [one_smul,smul_smul,mul_assoc] using hz
  cross := fun _ hx _ hz => (C.evenDir i (i+2) (by omega) (by omega) (by exact ⟨1, by omega⟩)
    _ hx _ hz).2

end IndexedSpokes

end Directions.Critical
