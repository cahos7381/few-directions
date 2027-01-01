/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemPool

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Complete systems for a regular even polygon together with its centre. -/

namespace System

open Complex

variable {m : ℕ} {x y z : ℂ} {P : Finset ℂ}

theorem vertical (hn : x ≠ y) (he : x.re=y.re) : color (x,y) = -1 := by
  rw [←I_sq,←code_unit norm_I]
  change code (y-x) = _
  rw [code_eq_iff_det (sub_ne_zero.mpr hn.symm) I_ne_zero]
  simp [det,he]

theorem vertical_line (h : Primitive P (x,y)) (he : color (x,y) = -1) : y.re = x.re := by
  rw [←I_sq,←code_unit norm_I] at he
  change code (y-x) = code I at he
  rw [code_eq_iff_det (sub_ne_zero.mpr h.2.2.1.symm) I_ne_zero] at he
  simpa [det,sub_eq_zero] using he

theorem root_codes (hm : 0 < m) (he : Even m) :
    codes (insert 0 (roots m)) ⊆ roots m := by
  intro c hc
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hc
  rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
  · contradiction
  · rw [zero_sub,code_neg,code_unit (roots_unit hm hy),sq]
    exact mul_mem_roots hm hy hy
  · rw [sub_zero,code_unit (roots_unit hm hx),sq]
    exact mul_mem_roots hm hx hx
  rw [code_chord (roots_unit hm hx) (roots_unit hm hy) hn,mem_roots hm,he.neg_pow,
    ←mem_roots hm]
  exact mul_mem_roots hm hx hy

theorem support_root (hm : 4 ≤ m) (he : Even m) :
    ∃ x ∈ roots m, x.im ≠ 0 ∧ 0 ≤ x.re ∧
      ∀ y ∈ insert (0:ℂ) (roots m), y ≠ 1 → y.re ≤ x.re := by
  have hp : 0 < m := by omega
  have hw : ∃ w ∈ roots m, w ≠ 1 ∧ w ≠ -1 := by
    by_contra! h
    have hs : roots m ⊆ {(1:ℂ),-1} := by
      intro w hw
      rw [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (h w hw)
    have hh := card_le_card hs
    rw [card_roots hp,card_pair (by norm_num)] at hh
    omega
  obtain ⟨w,hw,h₁,h₂⟩ := hw
  have hh : w ∈ (roots m).erase 1 := mem_erase.mpr ⟨h₁,hw⟩
  obtain ⟨x,hx,h⟩ := exists_max_image _ Complex.re ⟨_,hh⟩
  obtain ⟨h₃,hx⟩ := mem_erase.mp hx
  have h₄ : -w ∈ (roots m).erase 1 :=
    mem_erase.mpr ⟨mt neg_eq_iff_eq_neg.mp h₂,by rwa [mem_roots hp,he.neg_pow,←mem_roots hp]⟩
  have h₅ : 0 ≤ x.re := by
    have h₆ := h _ h₄
    rw [neg_re] at h₆
    linarith [h _ hh]
  refine ⟨_,hx,?_,h₅,?_⟩
  · intro hz
    have hu := normSq_apply x
    rw [normSq_eq_norm_sq,roots_unit hp hx,hz] at hu
    apply h₃
    apply Complex.ext
    · rw [one_re]
      nlinarith
    exact hz
  intro y hy hn
  rcases mem_insert.mp hy with rfl|hy
  · exact h₅
  exact h _ (mem_erase.mpr ⟨hn,hy⟩)

theorem roots_system (hm : 4 ≤ m) (he : Even m) :
    HasCompleteSystem (insert 0 (roots m)) := by
  have hp : 0 < m := by omega
  have h₁ : (1:ℂ) ∈ insert 0 (roots m) :=
    mem_insert_of_mem ((mem_roots hp).mpr (one_pow _))
  obtain ⟨x,hx,hn,_,hu⟩ := support_root hm he
  have hh : starRingEnd ℂ x ∈ roots m := by
    rw [mem_roots hp,←map_pow,(mem_roots hp).mp hx,map_one]
  have hn' : x ≠ starRingEnd ℂ x := fun hh => hn (conj_eq_iff_im.mp hh.symm)
  obtain ⟨y,hy,hd⟩ := shorten (P:=insert (0:ℂ) (roots m)) (mem_insert_of_mem hx) (mem_insert_of_mem hh) hn'
  rw [vertical hn' (conj_re x).symm] at hd
  have hy' := vertical_line hy hd
  have hx' : x.re ≤ 1 := (le_abs_self _).trans ((abs_re_le_norm x).trans_eq (roots_unit hp hx))
  apply of_special (B:=fun e => e.1=1 ∧ e.2.re ≤ x.re) hy
  · intro c hc hc'
    rw [hd] at hc'
    have hc₀ : -c ∈ roots m := by
      rw [mem_roots hp,he.neg_pow,←mem_roots hp]
      exact root_codes hp he hc
    have hc₁ : 1 ≠ -c := by
      intro ha
      apply hc'
      rw [ha,neg_neg]
    obtain ⟨z,hz,hh⟩ := shorten h₁ (mem_insert_of_mem hc₀) hc₁
    refine ⟨_,hz,⟨rfl,hu _ hz.2.1 hz.2.2.1.symm⟩,hh.trans ?_⟩
    change code (-c-1) = c
    rw [code_chord (roots_unit hp hc₀) norm_one hc₁.symm,mul_one,neg_neg]
  · intro f hf
    left
    rw [meets_iff,mul_comm]
    exact meets_iff.mp (meets_vertical (u:=f.2) (v:=f.1) rfl hy' hf.2 (by rw [hf.1];exact hx'))
  intro e he f hf
  exact Compatible.first (he.1.trans hf.1.symm)

end System

theorem PolygonWithCenter.system {P : Finset ℂ} (h : PolygonWithCenter P) :
    HasCompleteSystem P := by
  obtain ⟨hm,he,F,hF⟩ := h
  rw [←hasCompleteSystem_image_iff F,hF]
  exact System.roots_system hm he

end Directions.Critical
