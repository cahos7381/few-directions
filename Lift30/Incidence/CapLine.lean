/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.Occupancy.Basic

/-!
# Finite point sets with bounded line multiplicity
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift



variable {P X : Finset ℂ} {B C : ℕ} {x y p v d : ℂ}

/-- Every affine line meets the point set in at most `B` points. -/
def LineBound (P : Finset ℂ) (B : ℕ) : Prop :=
  ∀ X ⊆ P, Collinear ℝ (X : Set ℂ) → X.card ≤ B

namespace LineBound

theorem mono (h : LineBound P B) (hs : X ⊆ P) : LineBound X B :=
  fun A ha => h A (ha.trans hs)

theorem weaken (h : LineBound P B) (hbc : B ≤ C) : LineBound P C :=
  fun A ha hA => (h A ha hA).trans hbc

theorem of_general (hg : General P) : LineBound P 2 := by
  intro X hs hx
  by_contra! he
  obtain ⟨x,hx',y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp he
  refine hg _ (hs hx') _ (hs hy) _ (hs hz) hxy hxz hyz (hx.subset ?_)
  intro q hq
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  rcases hq with rfl|rfl|rfl <;> assumption

theorem general (h : LineBound P 2) : General P := by
  intro x hx y hy z hz hxy hxz hyz hc
  have ht := h {x,y,z} (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
    (by simpa using hc)
  simp [hxy,hxz,hyz] at ht

theorem by_diff (h : LineBound P B) (hs : X ⊆ P)
    (he : ∀ x ∈ X, ∃ r : ℝ, x-p = r • v) : X.card ≤ B := by
  refine h X hs ((collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨p,v,?_⟩)
  intro x hx
  obtain ⟨r,hr⟩ := he x hx
  exact ⟨r,sub_eq_iff_eq_add.mp hr⟩

theorem by_code (h : LineBound P B) (hs : X ⊆ P)
    (he : ∀ x ∈ X, x ≠ p → code (x-p) = d) : X.card ≤ B := by
  by_cases ht : ∃ y ∈ X, y ≠ p
  · obtain ⟨y,hy,hyp⟩ := ht
    apply h.by_diff hs (p:=p) (v:=y-p)
    intro x hx
    by_cases hxp : x = p
    · exact ⟨0,by simp [hxp]⟩
    obtain ⟨r,hr⟩ := (code_eq_iff (sub_ne_zero.mpr hxp) (sub_ne_zero.mpr hyp)).mp
      ((he x hx hxp).trans (he y hy hyp).symm)
    exact ⟨r,hr.symm⟩
  push Not at ht
  exact h.by_diff hs (p:=p) (v:=0) fun x hx => ⟨0,by simp [ht x hx]⟩

theorem code_count (h : LineBound P B) (x d : ℂ) :
    (P.filter fun y => code (y-x) = d).card ≤ B :=
  h.by_code (filter_subset ..) fun _ hy _ => (mem_filter.mp hy).2

theorem triple_count (h : LineBound P B) (hxy : x ≠ y) :
    (P.filter fun z => Collinear ℝ ({x,y,z} : Set ℂ)).card ≤ B := by
  apply h.by_code (p:=x) (d:=code (y-x)) (filter_subset ..)
  intro z hz hzx
  exact ((collinear_iff_code hxy hzx.symm).mp (mem_filter.mp hz).2).symm

theorem exists_third (h : LineBound P B) (hn : B < P.card) (hxy : x ≠ y) :
    ∃ z ∈ P, ¬Collinear ℝ ({x,y,z} : Set ℂ) := by
  by_contra! hz
  have ht := h.triple_count hxy
  rw [filter_true_of_mem hz] at ht
  exact hn.not_ge ht

end LineBound

end Directions.BandGap.Lift

