/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoPartners

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

def layer (h : ℝ) (A : Finset ℝ) := A.image (fun a => (⟨a,h⟩:ℂ))

theorem mem_layer : p∈layer t A ↔ p.re∈A ∧ p.im=t := by
  constructor
  · intro hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact ⟨ha,rfl⟩
  rintro ⟨ha,he⟩
  exact mem_image.mpr ⟨_,ha,Complex.ext rfl he.symm⟩

theorem point (h : ℝ) (ha : t∈A) : (⟨t,h⟩:ℂ)∈layer h A := mem_layer.mpr ⟨ha,rfl⟩

@[simp] theorem card_layer (t : ℝ) (A : Finset ℝ) : (layer t A).card=A.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Complex.re h)

theorem horizontal (hs : layer t A ⊆ P) (ha : 2 ≤ A.card) : code 1 ∈ codes P := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp ha
  have hn : (⟨x,t⟩:ℂ) ≠ (⟨y,t⟩:ℂ) := fun h => hxy (congrArg Complex.re h)
  have he := code_sub_mem (hs (point _ hx)) (hs (point _ hy)) hn
  rwa [(code_eq_iff_det (sub_ne_zero.mpr hn) one_ne_zero).mpr (by simp [det])] at he

theorem noncollinear (hs : layer t A ⊆ P) (ha : 2 ≤ A.card) (hp : p∈P) (hn : p.im≠t) :
    ¬Collinear ℝ (P : Set ℂ) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp ha
  intro hc
  have hh := Boundary.collinear_zero hc (hs (point _ hx)) (hs (point _ hy)) hp
  simp only [det,sub_re,sub_im,sub_self,zero_mul,sub_zero] at hh
  exact mul_ne_zero (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr hn) hh

theorem join (ha : Completion P a) (hp : p∈P) (hn : p.im ≠ a.im) :
    angle (p-a) ∈ angles P := by
  have hu : code (p-a)∈codes P := (completion_iff_joins.mp ha).2.2 _ hp
  obtain ⟨x,hx,y,hy,he,he'⟩ := mem_codes.mp hu
  obtain ⟨t,ht⟩ := (code_eq_iff (sub_ne_zero.mpr he)
    (sub_ne_zero.mpr (ne_of_apply_ne Complex.im hn))).mp he'
  have hn' : t≠0 := fun h => sub_ne_zero.mpr he (by rw [←ht,h,zero_smul])
  have hh : x.im ≠ y.im := by
    rw [← sub_ne_zero,← sub_im,← ht,im_scale,sub_im]
    exact mul_ne_zero hn' (sub_ne_zero.mpr hn)
  refine mem_angles.mpr ⟨x,hx,y,hy,hh,?_⟩
  rw [← ht,angle,angle,re_scale,im_scale,mul_div_mul_left _ _ hn']

theorem fixed {f : ℝ → ℝ} (hf : StrictMono f) (hs : ∀ x∈A, f x∈A)
    (ht : t∈A) : f t=t := by
  have he : A.image f=A := eq_of_subset_of_card_le (image_subset_iff.mpr hs)
    (card_image_of_injective _ hf.injective).ge
  apply idx_inj (hs _ ht) ht
  have hh : idx (A.image f) (f t) = idx A t := by
    unfold idx
    rw [filter_image,show (A.filter fun y => f y < f t) = A.filter (· < t) by
      ext y;simp [hf.lt_iff_lt],card_image_of_injective _ hf.injective]
  rwa [he] at hh


end TwoLine


end Directions.Critical
