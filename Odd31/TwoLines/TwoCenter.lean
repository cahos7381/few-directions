/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoNear

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

namespace Proper

theorem axes_centre (h : Proper A B) (hz : Z⊆{(0:ℂ)}) (h₀ : (0:ℂ)∈Z)
    (hb : Balanced (insert a (axes A B Z)) o) : o=0 := by
  by_contra hn
  by_cases hi : o.im=0
  · have hr : o.re≠0 := fun he => hn (Complex.ext he hi)
    have hu : (post B).card ≤ 1 := by
      apply singleton_bound hb sub_v Complex.re Complex.im re_scale im_scale
        (sub_ne_zero.mpr (Ne.symm hr))
      · intro p hp
        rw [sub_re,(mem_post.mp hp).2]
      · intro p hp
        rw [sub_im,hi,sub_zero]
        exact h.nz'.ne (mem_post.mp hp).1
      intro p hp
      rw [sub_re,sub_im,hi]
      exact (vertical_or_horizontal hz hp).imp (fun he => by rw [he]) (fun he => by rw [he,sub_self])
    rw [card_post] at hu
    have := h.den
    omega
  by_cases hr : o.re=0
  · have hu : (layer 0 A).card ≤ 1 := by
      apply singleton_bound hb sub_h Complex.im Complex.re im_scale re_scale
        (sub_ne_zero.mpr (Ne.symm hi))
      · intro p hp
        rw [sub_im,(mem_layer.mp hp).2]
      · intro p hp
        rw [sub_re,hr,sub_zero]
        exact h.nz.ne (mem_layer.mp hp).1
      intro p hp
      rw [sub_im,sub_re,hr]
      exact (vertical_or_horizontal hz hp).symm.imp (fun he => by rw [he])
        (fun he => by rw [he,sub_self])
    rw [card_layer] at hu
    have := h.num
    omega
  have ho : o=a := (mem_insert.mp hb.mem).resolve_right
    (fun hp => (vertical_or_horizontal hz hp).elim hr hi)
  subst a
  obtain ⟨p,hp,_,t,ht,he⟩ := hb.partner
    (mem_erase.mpr ⟨Ne.symm hn,mem_insert_of_mem (sub_z h₀)⟩)
  have hh := (mem_insert.mp (mem_erase.mp hp).2).resolve_left (mem_erase.mp hp).1
  have he' : p = (1-t) • o := by
    rw [zero_sub,smul_neg] at he
    rw [sub_smul,one_smul,←neg_sub (t • o) o]
    linear_combination he
  rcases vertical_or_horizontal hz hh with hr'|hi'
  · rw [he',re_scale] at hr'
    exact mul_ne_zero (by linarith) hr hr'
  rw [he',im_scale] at hi'
  exact mul_ne_zero (by linarith) hi hi'

theorem inserted_axis (h : Proper A B) (hz : Z⊆{(0:ℂ)}) (h₀ : (0:ℂ)∈Z)
    (ha : Completion (axes A B Z) a) : a.re=0 ∨ a.im=0 := by
  obtain ⟨o,ho,_⟩ := ha.2.center
  obtain rfl := h.axes_centre hz h₀ ho
  have hn : a≠0 := fun he => ha.1 (he.symm ▸ sub_z h₀)
  obtain ⟨p,hp,he,t,ht,hv⟩ := ho.partner (mem_erase.mpr ⟨hn,mem_insert_self _ _⟩)
  have hh := (mem_insert.mp (mem_erase.mp hp).2).resolve_left he
  rw [sub_zero,sub_zero] at hv
  rcases vertical_or_horizontal hz hh with hr|hi
  · rw [hv,re_scale] at hr
    exact Or.inl ((mul_eq_zero.mp hr).resolve_left ht.ne)
  rw [hv,im_scale] at hi
  exact Or.inr ((mul_eq_zero.mp hi).resolve_left ht.ne)

theorem full_if_critical (h : Proper A B) (hc : Critical (axes A B {0})) :
    paired A ∧ paired B ∧ gap A+gap B=0 := by
  have hz : ({0}:Finset ℂ)⊆{0} := Subset.refl _
  have hh := hc.count_add_one
  have he := hc.odd
  rw [h.directions hz,h.card_axes hz,card_singleton] at hh
  rw [h.card_axes hz,card_singleton] at he
  obtain ⟨k,hk⟩ := he
  exact (h.alternatives (by decide : 0≤1) ⟨k,by omega⟩ (by unfold quota;omega)).resolve_left
    (fun hh => Nat.zero_ne_one hh.1)

end Proper

end TwoLine


end Directions.Critical
