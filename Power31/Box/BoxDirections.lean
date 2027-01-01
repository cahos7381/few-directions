/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Box.BoxGeneric
public import Mathlib.Data.Int.Interval
public import Directions.Coordinates.Mantle27LiteralSlopes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

open Matrix MvPolynomial

/-! Count directions on the outer half of a symmetric difference box. -/

open Literal
variable {d q : ℕ} {u : Param d} {S A : Finset (Point d q)}

variable {k : ℕ}

abbrev Diff (d : ℕ) := Fin d → ℤ

def cube (d k : ℕ) : Finset (Diff d) :=
  Fintype.piFinset fun _ : Fin d => Icc (-(k:ℤ)) (k:ℤ)

theorem cube_iff {v : Diff d} :
    v ∈ cube d k ↔ ∀ i, -(k:ℤ) ≤ v i ∧ v i ≤ (k:ℤ) := by
  simp [cube,Fintype.mem_piFinset]

theorem cube_card (d k : ℕ) : (cube d k).card = (2*k+1)^d := by
  have ht : ((k:ℤ)+1+k).toNat = 2*k+1 := by omega
  simp [cube,Fintype.card_piFinset,Int.card_Icc,ht]

def push (u : Param d) (v : Diff d) : ℂ :=
  ⟨∑ i, u (false,some i) * v i,∑ i, u (true,some i) * v i⟩

@[simp] theorem push_neg (u : Param d) (v : Diff d) : push u (-v) = -push u v := by
  apply Complex.ext <;> simp [push,sum_neg_distrib]

@[simp] theorem push_add (u : Param d) (v w : Diff d) : push u (v+w) = push u v + push u w := by
  apply Complex.ext <;> simp [push,mul_add,sum_add_distrib]

theorem project_sub (u : Param d) (x y : Point d (2*k+1)) :
    ∃ v ∈ cube d (2*k), push u v = project u x - project u y := by
  refine ⟨fun i => ((x i).val:ℤ) - (y i).val,cube_iff.mpr ?_,?_⟩
  · intro i
    have hx := (x i).isLt
    have hy := (y i).isLt
    dsimp
    omega
  apply Complex.ext <;> simp [push,project,linear,mul_sub,sum_sub_distrib]

def shell (d k : ℕ) := cube d (2*k) \ cube d k

theorem shell_card (d k : ℕ) : (shell d k).card + (2*k+1)^d = (4*k+1)^d := by
  have hs : cube d k ⊆ cube d (2*k) := by
    intro v hv
    apply cube_iff.mpr
    intro i
    have := cube_iff.mp hv i
    omega
  have h := card_sdiff_add_card_eq_card hs
  rw [cube_card,cube_card,show 2*(2*k)=4*k by omega] at h
  exact h

theorem shell_neg {v : Diff d} (h : v ∈ shell d k) : -v ∈ shell d k := by
  have hm {w : Diff d} {r : ℕ} (hw : w ∈ cube d r) : -w ∈ cube d r := by
    apply cube_iff.mpr
    intro i
    rw [Pi.neg_apply]
    have := cube_iff.mp hw i
    omega
  obtain ⟨hu,hl⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨hm hu,fun he => hl (by simpa using hm he)⟩

theorem far (u : Param d) (k : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hs : ∃ v ∈ cube d (2*k), push u v = z) :
    ∃ v ∈ shell d k, push u v ≠ 0 ∧ code (push u v) = code z := by
  let H := {v ∈ cube d (2*k) | code (push u v) = code z}
  obtain ⟨a,ha,he⟩ := hs
  have h : a ∈ H := mem_filter.mpr ⟨ha,by rw [he]⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image H (fun w => ‖push u w‖) ⟨a,h⟩
  have hp : 0 < ‖push u v‖ := (norm_pos_iff.mpr (show push u a ≠ 0 by rwa [he])).trans_le (hm _ h)
  obtain ⟨hu,hc⟩ := mem_filter.mp hv
  refine ⟨v,mem_sdiff.mpr ⟨hu,?_⟩,norm_pos_iff.mp hp,hc⟩
  intro hl
  have ht : push u (v+v) = (2:ℝ) • push u v := by rw [push_add,two_smul]
  have hh : v+v ∈ H := by
    refine mem_filter.mpr ⟨cube_iff.mpr ?_,by rw [ht,code_smul _ (by norm_num : (2:ℝ) ≠ 0),hc]⟩
    intro i
    rw [Pi.add_apply]
    have := cube_iff.mp hl i
    omega
  have hh' := hm _ hh
  rw [ht,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh'
  linarith

/-- Every slope has a pair of opposite nonzero differences on the shell. -/
theorem direction_count (u : Param d) (k : ℕ) (S : Finset (Point d (2*k+1))) :
    2*(slopes (S.image (project u))).card + (2*k+1)^d ≤ (4*k+1)^d := by
  rw [card_slopes,card_lines,←shell_card]
  apply Nat.add_le_add_right
  let P := S.image (project u)
  let f : Diff d → ℂ := fun v => code (push u v)
  calc
    _ = ∑ _c ∈ codes P, 2 := by simp [P,mul_comm]
    _ ≤ ∑ c ∈ codes P, ((shell d k).filter fun v => f v = c).card := by
      apply sum_le_sum
      intro c hc
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hc
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      obtain ⟨v,hv,hz,he⟩ := far u k (sub_ne_zero.mpr hxy) (project_sub u a b)
      have hn : v ≠ -v := by
        intro hn
        have := congrArg (push u) hn
        rw [push_neg] at this
        exact hz (neg_eq_self.mp this.symm)
      exact one_lt_card.mpr ⟨v,mem_filter.mpr ⟨hv,he⟩,-v,
        mem_filter.mpr ⟨shell_neg hv,by simp only [f,push_neg,code_neg,he]⟩,hn⟩
    _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter];exact card_filter_le ..

theorem direction_ratio (hd : 1 ≤ d) (u : Param d) (k : ℕ) (S : Finset (Point d (2*k+1))) :
    2*(slopes (S.image (project u))).card < (2^d-1)*(2*k+1)^d := by
  have h := direction_count u k S
  have h' := Nat.pow_lt_pow_left (show 4*k+1 < 2*(2*k+1) by omega) (show d ≠ 0 by omega)
  rw [mul_pow] at h'
  rw [Nat.sub_mul,one_mul]
  omega

end Directions.BandGap.Lift.Box
