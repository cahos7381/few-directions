/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalRunFull

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Classifying an arbitrary configuration with four consecutive collinear positive singleton rays. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace CompleteRun

variable (h : CompleteRun P j)
include h

theorem middle : ∃ m n : ℕ, radii P 1 = halves m n := by
  by_cases he : (radii P 1).Nonempty
  · have hj := h.len
    have h₁ := h.run.second_unit (by omega)
    have chord (x : ℝ) (hx : x ∈ radii P 1) : 1-x ∈ angles P := by
      simpa using chord_axis (radii_mem one_ne_zero hx) (upper_mem h₁.1.one) one_ne_zero
    apply Chains.explicit
    refine ⟨he,?_,?_⟩
    · intro x hx hl
      rcases hl.eq_or_lt with he'|he'
      · exact Or.inl he'
      have e := h.run.first (by omega)
      have hg := mix_lt e.lt zero_lt_one zero_lt_one
      have hm := h.front.only e h.run.first_unit.1 h₁.1 (chord _ hx)
        (mix_chord h.run.first_unit.1.one h₁.minus)
        (sub_pos.mpr he') (sub_lt_self _ (radii_pos one_ne_zero hx)) hg.1 hg.2
      unfold mix at hm
      right;linarith
    intro x hx hl
    simpa using h.left_mem (chord _ hx) (sub_neg.mpr hl)
  exact ⟨0,0,by simp [halves,not_nonempty_iff_eq_empty.mp he]⟩

omit h in
theorem upper_row : p ∈ row (j+1) ↔ ∃ i : ℕ, i ≤ j ∧ p = spoke i := by
  simp [row,eq_comm]

theorem point_eq : P = model (radii P 1) (row (j+1)) := by
  ext z
  rw [mem_model,upper_row,upper_row]
  constructor
  · intro hz
    rcases point_cases hz with he|ha|ha|⟨i,hi,hh⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl ha)
    · rw [h.symmetric] at ha
      exact Or.inr (Or.inr (Or.inl ha))
    have hm := value_mem hi
    obtain ⟨hl,hu⟩ := h.all _ hm
    obtain ⟨k,hk,hk'⟩ := h.run.integer hm hl hu
    have h₁ := h.run.row k hk
    unfold spokeAt at hh
    rw [hk'] at hh
    refine Or.inr (Or.inr (Or.inr ?_))
    rcases hh with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · change x ∈ upper P k at hx
      rw [h₁.1,mem_singleton] at hx
      exact Or.inl ⟨k,hk,by rw [hx,one_smul]⟩
    change x ∈ lower P k at hx
    rw [h₁.2,mem_singleton] at hx
    exact Or.inr ⟨k,hk,by rw [hx,one_smul,neg_neg]⟩
  rintro (rfl|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,he⟩)
  · exact h.front.bal.mem
  · exact radii_mem one_ne_zero hx
  · rw [←h.symmetric] at hx
    exact radii_mem (neg_ne_zero.mpr one_ne_zero) hx
  · exact (h.run.row i hi).1.point
  have hh := lower_mem (h.run.row i hi).minus
  rwa [one_smul,←he,neg_neg] at hh

theorem exact_model : ∃ m n : ℕ, P = rowModel (j+1) m n := by
  obtain ⟨m,n,he⟩ := h.middle
  exact ⟨m,n,h.point_eq.trans (by rw [he,rowModel])⟩

end CompleteRun

theorem FourInChart.model (h : FourInChart P a b c d) (hp : Critical P) (ho : Balanced P 0) :
    ∃ (F : PlaneMap) (r m n : ℕ), F 0 = 0 ∧ 4 ≤ r ∧ P.image F = rowModel r m n := by
  obtain ⟨F,k,hf,hk,hr,hu⟩ := h.both hp ho
  have hg := hr.front (by omega) (hp.affine_critical F) (hf ▸ ho.image F)
  have ht : CompleteRun (P.image F) k := ⟨hg,hr,hk,hu⟩
  obtain ⟨m,n,he⟩ := ht.exact_model
  exact ⟨F,k+1,m,n,hf,by omega,he⟩

theorem four_chart_model (h : Critical P) (ho : Balanced P o) (hf : F o = 0)
    (hc : FourInChart (P.image F) a b c d) :
    ∃ (L : PlaneMap) (r m n : ℕ), L o = 0 ∧ 4 ≤ r ∧ P.image L = rowModel r m n := by
  obtain ⟨G,r,m,n,hg,hr,he⟩ := hc.model (h.affine_critical F) (hf ▸ ho.image F)
  rw [image_image] at he
  exact ⟨F.trans G,r,m,n,by rw [AffineEquiv.trans_apply,hf,hg],hr,he⟩

theorem four_chart (h : Critical P) (ho : Balanced P o) (hf : F o = 0)
    (hc : FourInChart (P.image F) a b c d) : Tricolumnar P := by
  obtain ⟨L,r,m,n,_,hr,he⟩ := h.four_chart_model ho hf hc
  exact ⟨L,r,m,n,by omega,he⟩

end Directions.Critical
