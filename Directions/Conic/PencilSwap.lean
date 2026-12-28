module

public import Directions.Conic.PencilThreshold

/-!
# Symmetry and affine invariance of the motion image count
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Wiring Wiring.Sectors
variable {P : Finset ℂ} {a b c p q x y : ℂ} {K i j H d A N Q : ℕ}
  {E : Finset (ℂ × ℂ)} {t r : ℂ × ℂ}

theorem equal_from_code (hg : General P) (ha : a∈P) (hb : b∈P) (hc : c∈P)
    (hab : a≠b) (hac : a≠c) (h : code (b-a) = code (c-a)) : b=c := by
  by_contra hne
  exact hg a ha b hb c hc hab hac hne ((collinear_iff_code hab hac).mpr h)

theorem matching_image (hg : General P) (ha : a∈P) (hb : b∈P) (hab : a≠b)
    (hx : x∈images P H a b) :
    ∃ y ∈ images P H b a, y≠x ∧ code (x-y)=code (a-b) := by
  obtain ⟨hx,hxa,s,hs,m,h₁,h₂,ht⟩ := mem_filter.mp hx
  let y := m+s•b
  have hd : x-y=s•(a-b) := by
    rw [←h₁,smul_sub,add_sub_add_left_eq_sub]
  have hn : x≠y := sub_ne_zero.mp
    (hd ▸ (smul_ne_zero hs (sub_ne_zero.mpr hab)))
  have he : code (x-y)=code (a-b) :=
    (code_eq_iff (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hab)).mpr ⟨s,hd.symm⟩
  have hy : y≠b := by
    intro h
    rw [h] at he hn
    exact hxa (equal_from_code hg hb hx ha hn.symm hab.symm he)
  exact ⟨y,mem_filter.mpr ⟨h₂,hy,s,hs,m,rfl,h₁.symm ▸ hx,ht⟩,hn.symm,he⟩

theorem images_le_swap (hg : General P) (ha : a∈P) (hb : b∈P) (hab : a≠b) :
    (images P H a b).card ≤ (images P H b a).card := by
  choose! f hf he hd using (fun x (h : x∈images P H a b) =>
    matching_image hg ha hb hab h)
  apply card_le_card_of_injOn f (fun _ h => hf _ h)
  intro x hx y hy h
  have hv := hd y hy
  have hn := he y hy
  rw [←h] at hv hn
  exact equal_from_code hg (mem_filter.mp (hf x hx)).1
    (mem_filter.mp hx).1 (mem_filter.mp hy).1 (he x hx) hn ((hd x hx).trans hv.symm)

theorem images_push (F : PlaneMap) (a b : ℂ) :
    (images P H a b).card ≤ (images (P.image F) H (F a) (F b)).card := by
  apply card_le_card_of_injOn F _ F.injective.injOn
  intro x hx
  obtain ⟨hx,hxa,s,hs,m,h₁,h₂,ht⟩ := mem_filter.mp hx
  let c := F m-s•F 0
  have he (z : ℂ) : c+s•F z=F (m+s•z) := by
    have hx := affine_sub F (m+s•z) m
    have hy := affine_sub F z 0
    rw [sub_zero] at hy
    rw [add_sub_cancel_left,map_smul,←hy,smul_sub] at hx
    rw [←sub_add_cancel (F (m+s•z)) (F m),hx]
    unfold c
    abel
  refine mem_filter.mpr ⟨mem_image_of_mem F hx,F.injective.ne hxa,s,hs,c,
    (he a).trans (congrArg F h₁),by rw [he]; exact mem_image_of_mem F h₂,ht.trans ?_⟩
  apply card_le_card_of_injOn F _ F.injective.injOn
  intro z hz
  obtain ⟨hz,h⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_image_of_mem F hz,(he z).symm ▸ mem_image_of_mem F h⟩

theorem images_affine (F : PlaneMap) (P : Finset ℂ) (H : ℕ) (a b : ℂ) :
    (images (P.image F) H (F a) (F b)).card=(images P H a b).card := by
  refine Nat.le_antisymm ?_ (images_push F a b)
  have h := images_push (P:=P.image F) (H:=H) F.symm (F a) (F b)
  simpa only [image_affine_symm,AffineEquiv.symm_apply_apply] using h

end Directions.ViewPencils
