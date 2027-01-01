/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilyKey

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {x y z u v : ℂ} {F G : PlaneMap}
  {A B A' B' : Finset ℝ} {a b q t : ℝ} {m n r s i j l : ℕ}

namespace FamilyKey

theorem balanced_neg (h₀ : 0 ∈ P) (h : ∀ z ∈ P, -z ∈ P) : Balanced P 0 := by
  have sub (v : ℂ) : (rayPts P 0 v).card ≤ (rayPts P 0 (-v)).card := by
    rw [←card_image_of_injective (rayPts P 0 v) neg_injective]
    apply card_le_card
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,t,ht,he⟩ := mem_rayPts.mp hx
    exact mem_rayPts.mpr ⟨h x hx,t,ht,by rw [he,zero_add,zero_add,smul_neg]⟩
  exact ⟨h₀,fun v _ => le_antisymm (sub _) (by simpa using sub (-v))⟩

theorem symmetric_model (A : Finset ℝ) (Q : Finset ℂ) :
    Balanced (Critical.model A Q) 0 :=
  balanced_neg (origin_model _ _) (fun _ h => neg_doubled h)

theorem balanced (k : FamilyKey) : Balanced k.model 0 := by
  cases k with
  | pencil A h₁ hmin hm => exact symmetric_model _ _
  | cross q m n hq hm hn => exact symmetric_model _ _
  | rows r m n hr hb => exact symmetric_model _ _
  | polygon s hs =>
    apply balanced_neg (mem_insert_self ..)
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · simp
    apply mem_insert_of_mem
    have he : Even (2*s) := ⟨s,by omega⟩
    have hp : 0 < 2*s := by omega
    rwa [mem_roots hp,he.neg_pow,←mem_roots hp]

theorem Realizes.four {k : FamilyKey} (hk : k.Realizes P) : FourFamilies P := by
  obtain ⟨F,hF⟩ := hk
  cases k with
  | pencil A h₁ hmin hm =>
    exact Or.inl (Or.inl ⟨F,A,⟨1,h₁⟩,fun _ h => zero_lt_one.trans_le (hmin _ h),hF⟩)
  | cross q m n hq hm hn =>
    exact Or.inl (Or.inr (Or.inl ⟨F,q,m,n,hq,hm,hm.trans hn,hF⟩))
  | rows r m n hr hb =>
    exact Or.inl (Or.inr (Or.inr ⟨F,r,m,n,hr,hF⟩))
  | polygon s hs =>
    have hc : P.card=2*s+1 := by
      rw [←card_image_of_injective _ F.injective,hF]
      exact polygon_card hs
    right
    rw [PolygonWithCenter,hc,Nat.add_sub_cancel]
    exact ⟨by omega,⟨s,by omega⟩,F,hF⟩

theorem Realizes.pull {k : FamilyKey} (hk : k.Realizes Q) (F : PlaneMap)
    (he : P.image F = Q) : k.Realizes P := by
  obtain ⟨G,hG⟩ := hk
  refine ⟨F.trans G,?_⟩
  change P.image (G ∘ F) = _
  rw [←image_image,he,hG]

/-- A map between two normalized configurations, with origins matched. -/
structure Match (P Q : Finset ℂ) (F : PlaneMap) : Prop where
  image : P.image F = Q
  zero : F 0 = 0

theorem match_of_balanced (h₁ : Balanced P 0) (h₂ : Balanced Q 0)
    (he : P.image F=Q) : Match P Q F :=
  ⟨he,(he ▸ h₁.image F : Balanced Q (F 0)).unique h₂⟩

theorem match_of_realizes {k l : FamilyKey} (h : k.Realizes P) (g : l.Realizes P) :
    ∃ F : PlaneMap, Match k.model l.model F := by
  obtain ⟨G,hG⟩ := h
  obtain ⟨H,hH⟩ := g
  refine ⟨G.symm.trans H,match_of_balanced k.balanced l.balanced ?_⟩
  change k.model.image (H ∘ G.symm) = _
  rw [←image_image,←hG,image_affine_symm,hH]

namespace Match

variable (h : Match P Q F)
include h

theorem card : P.card = Q.card := by
  rw [←h.image,card_image_of_injective _ F.injective]

theorem symm : Match Q P F.symm := by
  refine ⟨by rw [←h.image,image_affine_symm],?_⟩
  exact F.symm_apply_eq.mpr h.zero.symm

theorem mem_iff : F z ∈ Q ↔ z ∈ P := by
  rw [←h.image,mem_image]
  simp [F.injective.eq_iff]

theorem mem (hz : z ∈ P) : F z ∈ Q := h.mem_iff.mpr hz

theorem linear (z : ℂ) : F z = F.linear z := by rw [affine_linear,h.zero,add_zero]

theorem smul (a : ℝ) (z : ℂ) : F (a • z) = a • F z := by
  rw [h.linear,h.linear,map_smul]

theorem add (x y : ℂ) : F (x+y) = F x+F y := by rw [h.linear,h.linear,h.linear,map_add]

theorem sub (x y : ℂ) : F (x-y) = F x-F y := by rw [h.linear,h.linear,h.linear,map_sub]

theorem ne (hz : z ≠ 0) : F z ≠ 0 := by rwa [←h.zero,F.injective.ne_iff]

theorem coord (z : ℂ) : F z = z.re • F 1 + z.im • F I := by
  rw [←h.smul,←h.smul,←h.add]
  congr 1
  apply Complex.ext <;> simp

theorem det_eq (x y : ℂ) : det (F x) (F y) = det x y * det (F 1) (F I) := by
  rw [h.coord x,h.coord y]
  simp only [det,add_re,add_im,smul_re,smul_im,smul_eq_mul]
  ring

theorem det_ne : det (F 1) (F I) ≠ 0 := by
  intro he
  have hh := h.symm.det_eq (F 1) (F I)
  rw [he,zero_mul,F.symm_apply_apply,F.symm_apply_apply] at hh
  simp [det] at hh

end Match

end FamilyKey

end Directions.Critical
