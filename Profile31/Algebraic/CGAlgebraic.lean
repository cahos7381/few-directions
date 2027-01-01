/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Algebraic.CGAlgScale
public import Lehmer31.Complex.CGForward

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The logarithmic law for fixed templates with algebraic height ratios. -/

namespace ComplexGap

variable {T : Finset Point}

/-- Upper bound for a family of affine maps. The shifts are arbitrary complex numbers. -/
theorem algebraic_family {S : Finset Chart} (hr : ∀ z∈S, z.1≠0)
    (ha : ∀ z∈S, IsAlgebraic ℚ z.1) (L : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, 2≤k →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (((Algebraic.outputs S A).card+L-k:ℕ):ℝ)*(1+Real.log (1+(k:ℝ))) ≤ C*k := by
  obtain ⟨E⟩ := Algebraic.envelope ha
  let M := 2*E.base
  let B := Algebraic.budget S.card M L
  have hp : 0<M := Nat.mul_pos (by decide) E.base_pos
  have hb : 0<B := Algebraic.budget_pos hp
  have hl : 0≤Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  refine ⟨(B:ℝ)*(1+Real.log (M:ℝ)),by positivity,?_⟩
  intro k hk
  obtain ⟨n,H,hn,hs,hlog⟩ := E.scaled_blocks hr hk
  obtain ⟨A,h₀,h₁,hA,hbnd⟩ := H.cut hk hr hn hs L
  exact ⟨A,h₀,h₁,hA,Algebraic.promote hp hbnd hlog⟩

/-- A marked example of every size for a fixed algebraic-height template. -/
theorem algebraic_template (he : ∀ z∈T,z.2≠0)
    (ha : ∀ z∈T, ∀ w∈T, IsAlgebraic ℚ (z.2/w.2)) :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, 2≤k →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A T:ℝ)*(1+Real.log (1+(k:ℝ))) ≤ C*k := by
  obtain ⟨p,hp,ha'⟩ : ∃ p : Point, p.2≠0 ∧ ∀ z∈T, IsAlgebraic ℚ (p.2/z.2) := by
    by_cases h : T.Nonempty
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,he _ hp,ha p hp⟩
    exact ⟨(0,1),one_ne_zero,by simp [not_nonempty_iff_eq_empty.mp h]⟩
  let S := T.image (chart p)
  have hr : ∀ z∈S,z.1≠0 := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact div_ne_zero hp (he _ hw)
  have hS : ∀ z∈S, IsAlgebraic ℚ z.1 := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact ha' _ hw
  obtain ⟨E⟩ := Algebraic.envelope hS
  let M := 2*E.base
  let B := Algebraic.budget S.card M (T.card^2)
  have hm : 0<M := Nat.mul_pos (by decide) E.base_pos
  have hb : 0<B := Algebraic.budget_pos hm
  have hl : 0≤Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  refine ⟨(B:ℝ)*(1+Real.log (M:ℝ)),by positivity,?_⟩
  intro k hk
  obtain ⟨n,H,hn,hs,hlog⟩ := E.scaled_blocks hr hk
  obtain ⟨A,h₀,h₁,hA,hbnd⟩ := H.cut_scene he hp rfl hk hn hs
  exact ⟨A,h₀,h₁,hA,Algebraic.promote hm hbnd hlog⟩

/-- The two-sided law has no number-theoretic premise beyond algebraic height ratios. -/
theorem algebraic_order (ht : Admissible T)
    (ha : ∀ z∈T, ∀ w∈T, IsAlgebraic ℚ (z.2/w.2)) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧
      (∀ A : Finset ℂ, 2≤A.card →
        c*A.card ≤ (excess A T:ℝ)*(1+Real.log (1+(A.card:ℝ)))) ∧
      ∀ k : ℕ, 2≤k → ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A T:ℝ)*(1+Real.log (1+(k:ℝ))) ≤ C*k := by
  obtain ⟨D,hD,hd⟩ := fixed_template ht
  obtain ⟨C,hC,hc⟩ := algebraic_template ht.external ha
  refine ⟨D⁻¹,C,inv_pos.mpr hD,hC,?_,hc⟩
  intro A hA
  have hv : (A.card:ℝ)/T.card ≤ A.card := by
    by_cases h : T.card=0
    · simp [h]
    exact div_le_self (by positivity) (by exact_mod_cast (show 1≤T.card by omega))
  have hl : cost A.card T.card ≤ 1+Real.log (1+(A.card:ℝ)) :=
    add_le_add le_rfl (Real.log_le_log (by positivity) (add_le_add le_rfl hv))
  rw [inv_mul_le_iff₀ hD,←mul_assoc]
  exact (hd A hA).trans (mul_le_mul_of_nonneg_left hl (by positivity))

end ComplexGap

end Directions.Critical
