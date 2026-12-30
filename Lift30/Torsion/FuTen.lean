/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuOverlap

/-!
# Unique recovery of a maximal set from any ten of its points
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

theorem shared_roots (hw : IsPrimitiveRoot w 60) (hv : v ≠ 0)
    (ha : C ⊆ (model w i).image (u*·)) (hb : C ⊆ (model w j).image (v*·))
    (hc : 10 ≤ C.card) : i = j ∧ u = v := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨a,ha',ea⟩ := mem_image.mp (ha hx)
  obtain ⟨b,hb',eb⟩ := mem_image.mp (hb hx)
  have h₆ : 0 < 60 := by decide
  have eq : u/v = b/a := by
    rw [div_eq_div_iff hv (unit_ne (roots_unit h₆ (model_roots hw i ha'))),
        ea,mul_comm b,eb]
  obtain ⟨k,hk,he⟩ := hw.eq_pow_of_pow_eq_one (show (u/v)^60 = 1 by
    rw [eq, div_pow, (mem_roots h₆).mp (model_roots hw j hb'),
      (mem_roots h₆).mp (model_roots hw i ha'),div_one])
  have h : u = v*w^k := by
    rw [he, mul_div_cancel₀ _ hv]
  have hs : C ⊆ (alignedLabels i j k).image (fun a => u*w^a) := by
    intro x hx
    obtain ⟨y,hy,e⟩ := mem_image.mp (ha hx)
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb',eb⟩ := mem_image.mp (hb hx)
    have eq : w^((k+a)%60) = b := by
      rw [phase_power hw,pow_add]
      apply mul_left_cancel₀ hv
      rw [← mul_assoc,← h,e,eb]
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨ha',?_⟩,e⟩
    rwa [← model_mem hw (Nat.mod_lt _ h₆),eq]
  obtain ⟨hij,hk'⟩ := ten_labels i j ⟨k,hk⟩
    (hc.trans ((card_le_card hs).trans card_image_le))
  change k = 0 at hk'
  exact ⟨hij,by rw [h,hk',pow_zero,mul_one]⟩

/-- A ten-element set lies in at most one extremal torsion set. -/
theorem ten_unique (hA : Extremal A) (hB : Extremal B) (h₁ : C ⊆ A) (h₂ : C ⊆ B)
    (h : 10 ≤ C.card) : A = B := by
  have hw := Apex.edge_root (show 0 < 60 by decide)
  obtain ⟨i,u,_,rfl⟩ := (extremal_iff hw).mp hA
  obtain ⟨j,v,⟨k,hk,he⟩,rfl⟩ := (extremal_iff hw).mp hB
  have hv := unit_ne (roots_unit hk ((mem_roots hk).mpr he))
  obtain ⟨rfl,rfl⟩ := shared_roots hw hv h₁ h₂ h
  rfl


/-- The threshold in ten_unique cannot be decreased. The first two
models share nine points after one step of rotation. -/
theorem nine_common : ∃ A B C : Finset ℂ, Extremal A ∧ Extremal B ∧
    ¬Projective A B ∧ C.card = 9 ∧ C ⊆ A ∧ C ⊆ B := by
  let w := Apex.edge 60
  have h₆ : 0 < 60 := by decide
  have hw : IsPrimitiveRoot w 60 := Apex.edge_root h₆
  have hn := hw.ne_zero h₆.ne'
  have hr : Rotated (model w 0) ((model w 0).image (w*·)) := ⟨w,hn,rfl⟩
  let D := alignedLabels 0 1 1
  have hc : D.card = 9 := by decide +kernel
  have hd (x) (hx : x ∈ D) := (mem_filter.mp hx).1
  have hi : Set.InjOn (fun x : ℕ => w*w^x) ↑D := by
    intro x hx y hy he
    exact hw.pow_inj (labels_range _ _ (hd _ hx)) (labels_range _ _ (hd _ hy))
      (mul_left_cancel₀ hn he)
  refine ⟨_,_,D.image (fun x => w*w^x),
    rotated_model_extremal hw 0 h₆ ((mem_roots h₆).mpr hw.pow_eq_one),model_extremal hw 1,
    fun h => (by decide : (0:Fin 5) ≠ 1) ((projective_iff hw).mp (hr.follow h)),
    by rw [card_image_of_injOn hi,hc],?_,?_⟩
  · apply image_subset_iff.mpr
    exact fun a ha => mem_image_of_mem _ (mem_image_of_mem _ (hd _ ha))
  apply image_subset_iff.mpr
  intro x hx
  have h := mem_image_of_mem (fun k => w^k) (mem_filter.mp hx).2
  rwa [phase_power hw,pow_add,pow_one] at h

end Directions.BandGap.Lift.Fu
