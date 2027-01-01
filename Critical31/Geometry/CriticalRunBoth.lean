/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalReindex

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Propagating to both ends without a boundary condition at infinity. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

theorem FourInChart.begin (h : FourInChart P a b c d) (g : Front P) :
    ∃ F : PlaneMap, F 0 = 0 ∧ Run (P.image F) 3 := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h.complete g
  have hs := sub_pos.mpr h.ab.lt
  have h₁ := ha.reread a hs.ne'
  have h₂ := hb.reread a hs.ne'
  have h₃ := hc.reread a hs.ne'
  have h₄ := hd.reread a hs.ne'
  have e := h.ab.reread_pos ha hb a hs
  have f := h.bc.reread_pos hb hc a hs
  have u := h.cd.reread_pos hc hd a hs
  rw [show (a-a)/(b-a) = 0 by simp] at h₁ e
  rw [div_self hs.ne'] at h₂ e f
  rw [show (c-a)/(b-a) = 2 by rw [div_eq_iff hs.ne'];linarith] at h₃ f u
  rw [show (d-a)/(b-a) = 3 by rw [div_eq_iff hs.ne'];linarith] at h₄ u
  refine ⟨_,reread_zero a hs.ne',?_,?_⟩
  · intro i hi
    interval_cases i <;> norm_num <;> assumption
  intro i hi
  interval_cases i <;> norm_num <;> assumption

theorem Run.reverse (h : Run P j) :
    Run (P.image (reread j (by norm_num : (-1:ℝ) ≠ 0))) j := by
  have hn : (-1:ℝ) ≠ 0 := by norm_num
  constructor
  · intro i hi
    have hh := (h.row (j-i) (by omega)).reread j hn
    rw [div_neg,div_one,neg_sub,Nat.cast_sub hi,sub_sub_cancel] at hh
    exact hh
  intro i hi
  have hh := h.steps (j-(i+1)) (by omega)
  have h₁ := h.row (j-(i+1)) (by omega)
  have h₂ := h.row (j-(i+1)+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at h₂
  have he := hh.reread_neg h₁ h₂ j
  rw [Nat.cast_sub (by omega : i+1 ≤ j),Nat.cast_add,Nat.cast_one,sub_sub_cancel,
    show (j:ℝ) - ((j-(i+1))+1) = i by ring] at he
  exact he

theorem FourInChart.both (h : FourInChart P a b c d) (hp : Critical P) (ho : Balanced P 0) :
    ∃ (F : PlaneMap) (k : ℕ), F 0 = 0 ∧ 3 ≤ k ∧ Run (P.image F) k ∧
      ∀ t ∈ spokes (P.image F), 0 ≤ t ∧ t ≤ k := by
  obtain ⟨F,hf,hh⟩ := h.begin (h.front hp ho)
  have h₁ := hp.affine_critical F
  have h₂ : Balanced (P.image F) 0 := hf ▸ ho.image F
  obtain ⟨j,hj,hg,ht⟩ := hh.finish (hh.front (by decide) h₁ h₂) le_rfl
  have hn : (-1:ℝ) ≠ 0 := by norm_num
  let G := reread j hn
  have hz : G 0 = 0 := reread_zero _ _
  have hl : Run ((P.image F).image G) j := hg.reverse
  have h₃ := h₁.affine_critical G
  have h₄ : Balanced ((P.image F).image G) 0 := hz ▸ h₂.image G
  obtain ⟨k,hk,hr,hu⟩ := hl.finish (hl.front (by omega) h₃ h₄) hj
  refine ⟨F.trans G,k,by rw [AffineEquiv.trans_apply,hf,hz],by omega,?_⟩
  change Run (P.image (G ∘ F)) k ∧ ∀ t ∈ spokes (P.image (G ∘ F)), _
  rw [←image_image]
  refine ⟨hr,fun t ht' => ⟨?_,hu t ht'⟩⟩
  obtain ⟨s,hs,rfl⟩ := reread_onto j hn ht'
  rw [div_neg,div_one,neg_sub]
  exact sub_nonneg.mpr (ht _ hs)

end Directions.Critical
