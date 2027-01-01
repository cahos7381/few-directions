/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Repeated.SmallCycle
public import Atlas31.Repeated.SmallGolden

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes.SmallRate

variable {C : IndexedSpokes} {q : ℝ} (L : C.SmallRate q)
include L

theorem gold_same (hs : C.s=3) (hr : ∀ i, L.r i=1) : C.GoldenTriples q := by
  have ha (i : ℤ) : C.d i=2 ∨ C.d i=3 := by
    have h : C.d i ≤ 3 := (L.layer i).equal_card L.symm (hr i)
    have := L.many i
    omega
  obtain ⟨i,hi⟩ : ∃ i : ℤ, C.d (i+1) = C.d (i+2) := by
    have h : C.d 3=C.d 0 := by rw [show (3:ℤ)=0+C.s by omega,C.d_period]
    have h' : C.d 4=C.d 1 := by rw [show (4:ℤ)=1+C.s by omega,C.d_period]
    have := ha 0
    have := ha 1
    have := ha 2
    rcases (show C.d 1=C.d 2 ∨ C.d 2=C.d 3 ∨ C.d 3=C.d 4 by omega) with h₀|h₀|h₀
    · exact ⟨0,h₀⟩
    · exact ⟨1,h₀⟩
    exact ⟨2,h₀⟩
  have hf := L.triple_intro hs i rfl rfl hi.symm (hr i) (L.triple_anchor hs i (hr _))
  rcases ha i with h|h <;> rcases ha (i+1) with k|k <;> rw [h,k] at hf
  · exact Or.inl hf
  · exact Or.inr (Or.inr (Or.inl hf))
  · exact Or.inr (Or.inl hf)
  exact Or.inr (Or.inr (Or.inr (Or.inl hf)))

theorem gold_coeff (he : q^2=q+1) (i : ℤ) :
    L.r i=1 ∨
    (L.r i=q ∧ L.a i=q⁻¹ ∧ C.d (i+2)=2) ∨
    (L.r i=q⁻¹ ∧ L.a i=q⁻¹*q⁻¹ ∧ C.d i=2) := by
  have hi : q-1 = q⁻¹ := by rw [← one_div,eq_div_iff L.pos.ne'];linarith
  rcases lt_trichotomy 1 (L.r i) with h|h|h
  · obtain ⟨ha,hr,hd⟩ := (L.layer i).skew L.symm h
    change L.r i=1+q⁻¹ at hr
    exact Or.inr (Or.inl ⟨by linarith,ha,hd⟩)
  · exact Or.inl h.symm
  have hr' : 1 < (C.triple L.size i).rev.r := (one_lt_inv₀ (L.rp _)).mpr h
  obtain ⟨ha,hr,hd⟩ := (L.layer i).rev.skew L.symm hr'
  change (L.r i)⁻¹=1+q⁻¹ at hr
  change L.a i / L.r i=q⁻¹ at ha
  have hx : L.r i = q⁻¹ := by rw [← inv_eq_iff_eq_inv];linarith
  rw [div_eq_iff (L.rp i).ne',hx] at ha
  exact Or.inr (Or.inr ⟨hx,ha,hd⟩)

theorem gold_unit (hs : C.s=3) (he : q^2=q+1) (i : ℤ) :
    L.r i=1 ∨ L.r (i+1)=1 ∨ L.r (i+2)=1 := by
  by_contra! h
  have hr (j : ℤ) (hj : L.r j ≠ 1) : L.r j=q ∨ L.r j=q-1 := by
    have hi : q-1 = q⁻¹ := by rw [← one_div,eq_div_iff L.pos.ne'];linarith
    rw [hi]
    exact ((L.gold_coeff he j).resolve_left hj).imp And.left And.left
  have h₁ := L.triple_cycle hs i
  have h₂ := L.grow
  have h₃ : q^3=2*q+1 := by linear_combination (q+1)*he
  have h₄ : q < 2 := by nlinarith
  rcases hr _ h.1 with a|a <;> rcases hr _ h.2.1 with b|b <;> rcases hr _ h.2.2 with c|c <;>
    rw [a,b,c] at h₁ <;> linarith

theorem gold_anchor (hs : C.s=3) (he : q^2=q+1) (hn : ¬∀ i, L.r i=1) :
    ∃ i : ℤ, L.r (i-1)=1 ∧ L.r i ≠ 1 ∧ L.t i=1 := by
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  suffices ∃ j : ℤ, L.r (j-1)=1 ∧ L.r j ≠ 1 by
    obtain ⟨j,hj,hk⟩ := this
    have h := (L.triple_rel hs (j-1)).1
    rw [hj,sub_add_cancel,one_mul] at h
    exact ⟨j,hj,hk,h⟩
  by_cases h : L.r (i-1)=1
  · exact ⟨i,h,hi⟩
  have hh := L.gold_unit hs he (i-1-1)
  rw [sub_add_cancel,show i-1-1+2=i by omega] at hh
  exact ⟨_,hh.resolve_right (not_or.mpr ⟨h,hi⟩),h⟩

end IndexedSpokes.SmallRate

end Directions.Critical
