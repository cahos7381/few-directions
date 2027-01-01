/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Box.BoxDirections

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

/-! The shortest integral representatives of the directions of a projected box. -/

open Literal
variable {d m a b : ℕ} {u : Param d} {v w : Diff d}

def shortest (v : Diff d) : Prop :=
  ∀ w : Diff d, ∀ a b : ℕ, 0 < b → b < a → a • w ≠ b • v

def visible (d m : ℕ) := (cube d m).filter shortest

theorem visible_neg (hv : v ∈ visible d m) : -v ∈ visible d m := by
  obtain ⟨hc,hs⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨cube_iff.mpr ?_,?_⟩
  · intro i
    rw [Pi.neg_apply]
    have := cube_iff.mp hc i
    omega
  intro w a b hb hba he
  apply hs (-w) a b hb hba
  rw [smul_neg,he,smul_neg,neg_neg]

theorem cube_abs : v ∈ cube d m ↔ ∀ i, |v i| ≤ (m:ℤ) := by
  simp only [cube_iff,abs_le]

theorem shorter (hv : v ∈ cube d m) (h : b < a) (he : a • w = b • v) :
    w ∈ cube d m := by
  apply cube_abs.mpr
  intro i
  have h₁ := congrArg abs (congrFun he i)
  simp only [Pi.smul_apply,nsmul_eq_mul,abs_mul,Int.abs_natCast] at h₁
  have h₂ : (b:ℤ) ≤ a := by exact_mod_cast h.le
  apply (mul_le_mul_iff_right₀ (show 0 < (a:ℤ) by omega)).mp
  rw [h₁]
  exact mul_le_mul h₂ (cube_abs.mp hv i) (abs_nonneg _) (by omega)

theorem push_nsmul (u : Param d) (k : ℕ) (v : Diff d) :
    push u (k • v) = (k:ℝ) • push u v := by
  induction k with
  | zero => exact Complex.ext (by simp [push]) (by simp [push])
  | succ k ih => rw [succ_nsmul,push_add,ih,Nat.cast_succ,add_smul,one_smul]

theorem project_difference (u : Param d) (x y : Point d (m+1)) :
    ∃ v ∈ cube d m, push u v = project u x - project u y := by
  refine ⟨fun i => ((x i).val:ℤ) - (y i).val,cube_iff.mpr ?_,?_⟩
  · intro i
    have hx := (x i).isLt
    have hy := (y i).isLt
    omega
  apply Complex.ext <;> simp [push,project,linear,mul_sub,sum_sub_distrib]

theorem shortest_rep (u : Param d) (m : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hs : ∃ v ∈ cube d m, push u v = z) :
    ∃ v ∈ visible d m, push u v ≠ 0 ∧ code (push u v) = code z := by
  let U := {v ∈ cube d m | push u v ≠ 0 ∧ code (push u v) = code z}
  obtain ⟨a,ha,he⟩ := hs
  have h : a ∈ U := mem_filter.mpr ⟨ha,by rw [he];exact ⟨hz,rfl⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_min_image U (fun w => ‖push u w‖) ⟨a,h⟩
  obtain ⟨hu,hp,hc⟩ := mem_filter.mp hv
  refine ⟨v,mem_filter.mpr ⟨hu,?_⟩,hp,hc⟩
  intro w a b hb hba he
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have ha' : (b:ℝ) < a := by exact_mod_cast hba
  have ha₀ := hb'.trans ha'
  have hs := congrArg (push u) he
  rw [push_nsmul,push_nsmul] at hs
  have hw : push u w ≠ 0 := by
    intro hh
    rw [hh,smul_zero] at hs
    exact smul_ne_zero hb'.ne' hp hs.symm
  have he' : code (push u w) = code z := by
    rw [← code_smul _ ha₀.ne',hs,code_smul _ hb'.ne',hc]
  have hlo := hm w (mem_filter.mpr ⟨shorter hu hba he,hw,he'⟩)
  have hhi := congrArg norm hs
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha₀.le,Real.norm_of_nonneg hb'.le] at hhi
  exact (mul_lt_mul_of_pos_right ha' (norm_pos_iff.mpr hp)).not_ge
    ((mul_le_mul_of_nonneg_left hlo ha₀.le).trans_eq hhi)

/-- Two distinct opposite visible vectors represent each direction. -/
theorem count_visible (u : Param d) (m : ℕ) (S : Finset (Point d (m+1))) :
    2*(slopes (S.image (project u))).card ≤ (visible d m).card := by
  rw [card_slopes,card_lines]
  let P := S.image (project u)
  let f : Diff d → ℂ := fun v => code (push u v)
  calc
    _ = ∑ _c ∈ codes P, 2 := by simp [P,mul_comm]
    _ ≤ ∑ c ∈ codes P, ((visible d m).filter fun v => f v = c).card := by
      apply sum_le_sum
      intro c hc
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hc
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      obtain ⟨v,hv,hz,he⟩ := shortest_rep u m (sub_ne_zero.mpr hxy) (project_difference u a b)
      have hn : v ≠ -v := by
        intro hn
        have := congrArg (push u) hn
        rw [push_neg] at this
        exact hz (neg_eq_self.mp this.symm)
      exact one_lt_card.mpr ⟨v,mem_filter.mpr ⟨hv,he⟩,-v,
        mem_filter.mpr ⟨visible_neg hv,by simp only [f,push_neg,code_neg,he]⟩,hn⟩
    _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter];exact card_filter_le ..

end Directions.BandGap.Lift.Box
