/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondUpper.CGTaperDual

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Sharp

/-! Integer-coset predecessors. Every nonempty class of m good
starting points has at least m+1 possible target sites. -/

open Taper Tail Fibres

variable {q x y z : ℂ} {A B X : Finset ℂ} {F G : ℂ → ℝ}

def pred (X : Finset ℂ) (q y : ℂ) :=
  X.filter fun x => q*x-y∈horizontal

theorem mem_pred : x∈pred X q y ↔ x∈X ∧ q*x-y∈horizontal := mem_filter

theorem pred_subset (X : Finset ℂ) (q y : ℂ) : pred X q y ⊆ X := filter_subset ..

theorem pred_same (X : Finset ℂ) (q : ℂ) (hy : y-z∈horizontal) :
    pred X q y = pred X q z := by
  ext x
  simp only [mem_pred,and_congr_right_iff]
  intro _
  exact ⟨fun h => by simpa using horizontal.add_mem h hy,
    fun h => by simpa using horizontal.sub_mem h hy⟩

theorem pred_count (hq : q≠0) (hx : x∈good B q) :
    (pred (good B q) q (q*x)).card+1 ≤ (cell B horizontal (q*x)).card := by
  let X := good B q
  let P := pred X q (q*x)
  let Y := P.image (q*·)
  have he : q*x∈Y :=
    mem_image_of_mem _ (mem_pred.mpr ⟨hx,by simp⟩)
  obtain ⟨z,hz,hh⟩ := endpoint he (AddSubgroup.mem_zmultiples (1:ℂ)) one_ne_zero
  have hz' : z∈B := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_sdiff.mp hz).1
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (mem_pred.mp hw).1).2.2
  have hs : insert z Y ⊆ cell B horizontal (q*x) := by
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact member.mpr ⟨hz',hh⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_pred.mp hw
    exact member.mpr ⟨(mem_filter.mp h₁).2.1,h₂⟩
  have hv := card_le_card hs
  rw [card_insert_of_notMem (mem_sdiff.mp hz).2,
    show Y.card=P.card from card_image_of_injective _ (mul_right_injective₀ hq)] at hv
  exact hv

theorem charge (hq : q≠0) (hf : ∀ x∈good B q, 0≤F x)
    (hg : ∀ y∈B, (∑ x∈pred (good B q) q y, F x) ≤
      (((pred (good B q) q y).card:ℝ)+1)*G y) :
    (∑ x∈good B q, F x) ≤ ∑ y∈B, G y := by
  let X := good B q
  let m (y : ℂ) : ℝ := (pred X q y).card
  have hl (x : ℂ) (hx : x∈X) :
      F x ≤ ∑ y∈cell B horizontal (q*x), F x/(m y+1) := by
    have hp : 0<m (q*x)+1 := by unfold m;positivity
    have hc : m (q*x)+1 ≤ ((cell B horizontal (q*x)).card:ℝ) := by
      unfold m X
      exact_mod_cast pred_count hq hx
    calc
      _ ≤ ((cell B horizontal (q*x)).card:ℝ)*(F x/(m (q*x)+1)) := by
        rw [←mul_div_assoc,le_div_iff₀ hp,mul_comm]
        exact mul_le_mul_of_nonneg_right hc (hf x hx)
      _ = _ := by
        rw [←nsmul_eq_mul,←sum_const]
        refine sum_congr rfl fun y hy => ?_
        unfold m
        rw [pred_same X q (member.mp hy).2]
  have hr (y : ℂ) (hy : y∈B) : (∑ x∈pred X q y, F x/(m y+1)) ≤ G y := by
    rw [←sum_div,div_le_iff₀ (by unfold m;positivity),mul_comm]
    exact hg y hy
  apply (sum_le_sum hl).trans
  apply le_trans _ (sum_le_sum hr)
  apply le_of_eq
  simp only [cell,pred,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have he : y-q*x∈horizontal ↔ q*x-y∈horizontal := by
    rw [←neg_sub (q*x) y,horizontal.neg_mem_iff]
  rw [he]

end Directions.Critical.ComplexGap.Sharp
