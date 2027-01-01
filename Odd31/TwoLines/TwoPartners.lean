/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenCriterion
public import Odd31.Boundary.BoundaryCover

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

/-- The projection in any fixed direction, either coordinate or an
arbitrary linear functional, is constant and nonzero on the differences
from a point off the supporting line. -/
theorem partners (hb : Balanced P o) (hX : X⊆P) (f : ℂ → ℝ)
    (hf : ∀ r : ℝ, ∀ z, f (r • z)=r*f z)
    (ht : t≠0) (hl : ∀ p∈X, f (p-o)=t)
    (hm : ∀ p∈X, ∀ q∈P, ∀ r:ℝ, r<0 → q-o=r • (p-o) → q∈Y) : X.card ≤ Y.card := by
  have h₀ : f 0=0 := by simpa only [zero_smul,zero_mul] using hf 0 0
  have hn (p : ℂ) (hp : p∈X) : p≠o := by
    rintro rfl
    exact ht ((hl _ hp).symm.trans (by rw [sub_self,h₀]))
  have hi : Set.InjOn (fan o) (X : Set ℂ) := by
    intro p hp q hq he
    obtain ⟨r,hr⟩ := (code_eq_iff (sub_ne_zero.mpr (hn _ hp)) (sub_ne_zero.mpr (hn _ hq))).mp he
    have hh := congrArg f hr
    rw [hf,hl _ hp,hl _ hq] at hh
    have he : r=1 := (mul_right_cancel₀ ht (hh.trans (one_mul _).symm))
    rw [he,one_smul] at hr
    exact sub_left_inj.mp hr.symm
  have hs : X.image (fan o) ⊆ Y.image (fan o) := by
    intro l hl'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hl'
    obtain ⟨q,hq,_,r,hr,he⟩ := hb.partner (mem_erase.mpr ⟨hn p hp,hX hp⟩)
    have hq' := hm _ hp _ (mem_erase.mp hq).2 r hr he
    exact mem_image.mpr ⟨q,hq',by simp only [fan,he,code_smul _ hr.ne]⟩
  have hu := (card_le_card hs).trans card_image_le
  rwa [card_image_of_injOn hi] at hu

/-- If all points outside an occupied line through the centre lie on a
second transverse line, each of them requires a separate added point. -/
theorem singleton_bound (hb : Balanced (insert a P) o) (hX : X⊆P) (f g : ℂ → ℝ)
    (hf : ∀ r : ℝ, ∀ z, f (r • z)=r*f z)
    (hg : ∀ r : ℝ, ∀ z, g (r • z)=r*g z) (ht : t≠0)
    (hl : ∀ p∈X, f (p-o)=t) (hn : ∀ p∈X, g (p-o)≠0)
    (hu : ∀ p∈P, f (p-o)=t ∨ g (p-o)=0) : X.card ≤ 1 := by
  rw [←card_singleton a]
  refine partners hb (hX.trans (subset_insert a P)) f hf ht hl ?_
  intro p hp q hq r hr he
  rcases mem_insert.mp hq with rfl|hq
  · exact mem_singleton_self _
  rcases hu _ hq with hu|hu
  · rw [he,hf,hl _ hp] at hu
    have hh := mul_right_cancel₀ ht (hu.trans (one_mul _).symm)
    linarith
  rw [he,hg] at hu
  exact (mul_ne_zero hr.ne (hn _ hp) hu).elim

theorem opposite_bound (hb : Balanced P o) (hX : X⊆P) (f : ℂ → ℝ)
    (hf : ∀ r : ℝ, ∀ z, f (r • z)=r*f z)
    (ht : t≠0) (hl : ∀ p∈X, f (p-o)=t) : 2*X.card+1 ≤ P.card := by
  have h₀ : f 0=0 := by simpa only [zero_smul,zero_mul] using hf 0 0
  have hs : X⊆P.erase o := by
    intro p hp
    refine mem_erase.mpr ⟨?_,hX hp⟩
    rintro rfl
    exact ht ((hl _ hp).symm.trans (by rw [sub_self,h₀]))
  have he : X.card ≤ (P.erase o \ X).card := by
    refine partners hb hX f hf ht hl ?_
    intro p hp q hq r hr he'
    have he : f (q-o)=r*t := by rw [he',hf,hl _ hp]
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_,hq⟩,?_⟩
    · rintro rfl
      rw [sub_self,h₀] at he
      exact mul_ne_zero hr.ne ht he.symm
    intro hh
    rw [hl _ hh] at he
    exact hr.not_ge (zero_le_one.trans (mul_right_cancel₀ ht (he.symm.trans (one_mul _).symm)).ge)
  rw [card_sdiff_of_subset hs] at he
  have := card_erase_add_one hb.mem
  have := card_le_card hs
  omega

theorem im_scale (r : ℝ) (p : ℂ) : (r • p).im=r*p.im := by simp
theorem re_scale (r : ℝ) (p : ℂ) : (r • p).re=r*p.re := by simp

theorem large_line_centre (ha : Completion P a) (hb : Balanced (insert a P) o)
    (hL : L⊆P) (hl : ∀ p∈L, p.im=t) (h : P.card < 2*L.card) : o.im=t := by
  by_contra he
  have hh := opposite_bound hb (hL.trans (subset_insert a P)) Complex.im im_scale
    (sub_ne_zero.mpr (Ne.symm he)) (by intro p hp; rw [sub_im,hl _ hp])
  rw [card_insert_of_notMem ha.1] at hh
  omega


end TwoLine


end Directions.Critical
