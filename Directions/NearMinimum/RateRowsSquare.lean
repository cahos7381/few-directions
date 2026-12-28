module

public import Directions.NearMinimum.RateRowsPower

/-!
# A missing product confines each rotation to a square coset
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}

theorem doubles_group (hg : IsFiniteSubgroup H') : IsFiniteSubgroup (doubles H') := by
  refine ⟨mem_image.mpr ⟨1,hg.one_mem,one_mul _⟩,?_,?_⟩
  · intro x y hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,hg.mul_mem hu hv,mul_mul_mul_comm ..⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_,hg.inv_mem hu,by rw [mul_inv_rev]⟩

theorem shift_all (hg : IsFiniteSubgroup H') (h : 1∈translate x' H') :
    translate x' H'=H' := by
  have hx : x'∈H' := by simpa using hg.inv_mem (shifted.mp h)
  exact eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ h => hg.mul_mem hx h))
    (card_translate ..).ge

namespace FullShape
variable (fs : FullShape X' W' V' H')
include fs

theorem forced_squares (ha : a'∈X') (hx : x'∈X') (hm : a'*x'∉W') :
    translate (x'/a') (doubles H') ⊆ V' := by
  intro y hy
  obtain ⟨t,ht,rfl⟩ := mem_translate_iff.mp hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  by_contra h
  apply hm
  rw [fs.read]
  refine ⟨_,fs.action _ (fs.group.inv_mem hu) _ ha,_,fs.action _ hu _ hx,?_,?_⟩
  · rw [mul_div_mul_comm,div_eq_mul_inv u,inv_inv,mul_comm]
    exact h
  rw [mul_mul_mul_comm,inv_mul_cancel,one_mul]

theorem drop (hsq : SquareBound G) (ha : a'∈X') (hx : x'∈X') (hm : a'*x'∉W') :
    FullShape X' W' V' V' ∨ H'.card=4 := by
  have ht := fs.forced_squares ha hx hm
  have hl := card_le_card ht
  rw [card_translate,fs.count] at hl
  by_cases hh : (doubles H').card=3
  · have hv := eq_of_subset_of_card_le ht (by rw [card_translate,fs.count,hh])
    have hg := doubles_group fs.group
    have ho := fs.origin
    rw [←hv] at ho
    have he : V'=doubles H' := hv.symm.trans (shift_all hg ho)
    exact Or.inl ⟨he.symm ▸ hg,fun _ h => fs.action _ (fs.ratios h),Subset.refl _,
      fs.count,fs.origin,fs.read⟩
  have hn := card_le_card fs.ratios
  rw [fs.count] at hn
  have hw := square_ways fs.group hsq (Subset.refl H')
  unfold ways at hw
  right
  split at hw
  next h => rw [Nat.even_iff] at h;omega
  omega

end FullShape

end Board

end CompleteViews

end Directions
