/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoLayer

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

/-- An ordered progression, indexed from zero. -/
def AP (A : Finset ℝ) (d : ℝ) : Prop :=
  ∀ i : ℕ, i < A.card → value A i = value A 0 + (i:ℝ)*d

structure Differences (A B D : Finset ℝ) : Prop where
  hit : ∀ x∈A, ∀ y∈B, y-x∈D
  bound : D.card+1 ≤ A.card+B.card

namespace Differences

private theorem stair {a b : ℝ} (h₁ : ∀ x∈A, b-x∈D) (h₂ : ∀ y∈B, y-a∈D)
    (hn : ∀ x∈A, ∀ y∈B, b-x≠y-a) :
    A.card+B.card ≤ D.card := by
  have h := card_le_card (union_subset (image_subset_iff.mpr h₁) (image_subset_iff.mpr h₂))
  have hd : Disjoint (A.image (b-·)) (B.image (·-a)) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,he⟩ := mem_image.mp hq
    exact hn _ hx _ hy he.symm
  rwa [card_union_of_disjoint hd,card_image_of_injective _ (fun _ _ he => sub_right_inj.mp he),
    card_image_of_injective _ (fun _ _ he => sub_left_inj.mp he)] at h

variable {a b x y : ℝ}

theorem rank (h : Differences A B D) (ha : a∈A) (hb : b∈B) :
    idx D (b-a)=revIdx A a+idx B b := by
  have hu : revIdx A a+idx B b ≤ idx D (b-a) := by
    let m := A.max' ⟨a,ha⟩
    have hm : m∈A := max'_mem _ _
    refine stair (a:=m) (b:=b) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h.hit _ hx _ hb,by linarith⟩
    · intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨h.hit _ hm _ hy,by linarith [show a≤m from le_max' _ _ ha]⟩
    intro x hx y hy
    have hh : x≤m := le_max' _ _ (mem_filter.mp hx).1
    have hy' := (mem_filter.mp hy).2
    linarith
  have hv : idx A a+revIdx B b ≤ revIdx D (b-a) := by
    let m := A.min' ⟨a,ha⟩
    have hm : m∈A := min'_mem _ _
    refine stair (a:=m) (b:=b) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h.hit _ hx _ hb,by linarith⟩
    · intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨h.hit _ hm _ hy,by linarith [show m≤a from min'_le _ _ ha]⟩
    intro x hx y hy
    have hh : m≤x := min'_le _ _ (mem_filter.mp hx).1
    have hy' := (mem_filter.mp hy).2
    linarith
  have := idx_add ha
  have := idx_add hb
  have := idx_add (h.hit _ ha _ hb)
  have := h.bound
  omega

theorem step (h : Differences A B D) (hi : i+1<A.card) (hj : j+1<B.card) :
    value A (i+1)-value A i = value B (j+1)-value B j := by
  have hi' : i<A.card := by omega
  have hj' : j<B.card := by omega
  have he : value B (j+1)-value A (i+1)=value B j-value A i := by
    apply idx_inj (h.hit _ (value_mem hi) _ (value_mem hj))
      (h.hit _ (value_mem hi') _ (value_mem hj'))
    rw [h.rank (value_mem hi) (value_mem hj),h.rank (value_mem hi') (value_mem hj'),
      value_idx hj,value_idx hj']
    have h₁ := idx_add (value_mem hi)
    have h₂ := idx_add (value_mem hi')
    rw [value_idx hi] at h₁
    rw [value_idx hi'] at h₂
    omega
  linarith

theorem ap_of_step (h : ∀ i, i+1<A.card → value A (i+1)-value A i=d) : AP A d := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have := ih (by omega)
    push_cast
    linarith [h i hi]

theorem structure_ap (h : Differences A B D) (ha : 2≤A.card) (hb : 2≤B.card) :
    ∃ d : ℝ, 0<d ∧ AP A d ∧ AP B d := by
  exact ⟨_,sub_pos.mpr (value_lt (by decide : 0<1) hb),
    ap_of_step (fun _ hi => h.step hi hb),ap_of_step (fun _ hj => (h.step ha hj).symm.trans
      (h.step ha hb))⟩

end Differences


end TwoLine


end Directions.Critical
