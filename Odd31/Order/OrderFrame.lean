/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderLevels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

namespace Rows

open Complex

variable {r m n i j : ℕ} {x y : ℂ} {f : ℂ → ℂ}

structure Frame (r m n i j : ℕ) (f : ℂ → ℂ) : Prop where
  map : Centered (rowModel r m n) (rowModel r i j) f
  size : 2≤r
  flat : (f (spoke 0)).im=(f (spoke 1)).im

namespace Frame

variable (h : Frame r m n i j f)
include h

theorem height : (f (spoke 0)).im=1 ∨ (f (spoke 0)).im= -1 :=
  outside_height h.map h.size h.flat

theorem up_iff (hx : x ∈ rowModel r m n) :
    x.im=1 ↔ (f x).im = (f (spoke 0)).im := by
  have ha := top0 m n h.size
  have hb := top1 m n h.size
  have hn := (h.map.pair ha hb).not.mpr top_ne
  have he := h.map.orient.zero ha hb hx
  rw [level_iff (x:=spoke 0) (y:=spoke 1) rfl top_ne,level_iff h.flat hn] at he
  exact he

theorem up (hx : x ∈ rowModel r m n) (he : x.im=1) :
    (f x).im = (f (spoke 0)).im := (h.up_iff hx).mp he

theorem middle_im (hx : x ∈ rowModel r m n) (he : x.im=0) : (f x).im=0 := by
  by_cases hn : x=0
  · rw [hn,h.map.fixed]; rfl
  by_contra ha
  have hb : (f x).im ≠ (f (spoke 0)).im :=
    (h.up_iff hx).not.mp (by rw [he];norm_num)
  have hc : (-(f x)).im = (f (spoke 0)).im := by
    have hh := (row_y (h.map.orient.maps hx)).resolve_left ha
    rw [neg_im]
    have hd := h.height
    grind
  obtain ⟨z,hz,hu⟩ := h.map.orient.onto (neg_doubled (h.map.orient.maps hx))
  have hv := (h.up_iff hz).mpr (by rw [hu,hc])
  have hf := (h.map.radial hx hz).mpr (by rw [hu,det_neg_right,det_self,neg_zero])
  exact zero_ne_one ((xline he hn).mp hf |>.symm.trans hv)

theorem opposite (hx : x ∈ rowModel r m n) (he : x.im=1) : f (-x) = -f x := by
  have hx' := neg_doubled hx
  have hu := h.up hx he
  have hv : (f (-x)).im ≠ (f x).im := by
    rw [hu]
    exact (h.up_iff hx').not.mp (by norm_num [he])
  have hw : (f x).im = 1 ∨ (f x).im = -1 := by rw [hu];exact h.height
  have ht := (h.map.radial hx hx').mp (by rw [det_neg_right,det_self,neg_zero])
  have hn : f (-x) ≠ 0 := (h.map.ne hx').mpr
    (neg_ne_zero.mpr fun e => zero_ne_one (by rw [e] at he;exact he))
  have hm : (f (-x)).im ≠ 0 := by
    intro hz
    have hs := (xline hz hn).mp (show det (f (-x)) (f x) = 0 by rw [det_swap,ht,neg_zero])
    rcases hw with hr|hr <;> linarith
  have hl := (row_y (h.map.orient.maps hx')).resolve_left hm
  have hk : (f (-x)).im = -(f x).im := by grind
  apply Complex.ext _ hk
  rw [neg_re]
  rw [det,hk] at ht
  rcases hw with hr|hr <;> rw [hr] at ht <;> linarith

theorem index (a : ℕ) (ha : a<r) :
    ∃ b : ℕ, b<r ∧ (f (spoke a)).re = (f (spoke 0)).im * b := by
  have hx := FamilyKey.rows_member m n ha
  have he := h.up hx rfl
  rcases h.height with hh|hh
  · obtain ⟨b,hb,hb'⟩ := top (h.map.orient.maps hx) (he.trans hh)
    exact ⟨b,hb,by rw [hh,hb',one_mul];rfl⟩
  obtain ⟨b,hb,hb'⟩ := bottom (h.map.orient.maps hx) (he.trans hh)
  exact ⟨b,hb,by rw [hh,hb',neg_one_mul,neg_re];rfl⟩

end Frame

theorem index_unique (U : ℕ → ℕ) (hu : ∀ a < r, U a < r)
    (hm : ∀ a b, a<b → b<r → U a < U b) (a : ℕ) (ha : a<r) : U a = a := by
  have hl (w v : ℕ) (hw : w+v<r) : U w + v ≤ U (w+v) := by
    induction v with
    | zero => simp
    | succ v ih =>
      have ht := hm (w+v) (w+(v+1)) (by omega) hw
      have := ih (by omega)
      omega
  have he := hl 0 a (by omega)
  rw [zero_add] at he
  have ht := hl a (r-1-a) (by omega)
  have hf := hu (a+(r-1-a)) (by omega)
  omega

theorem Frame.affine_top (h : Frame r m n i j f) :
    ∃ d : ℝ, (d=1 ∨ d= -1) ∧
      ∀ a : ℕ, a<r → (f (spoke a)).re = (f (spoke 0)).re + d*a := by
  let e := (f (spoke 0)).im
  have he : e*e=1 := by
    rcases h.height with h|h <;> norm_num [e,h]
  let U (a : ℕ) := if ha : a<r then (h.index a ha).choose else 0
  have hu (a : ℕ) (ha : a<r) : U a<r ∧ (f (spoke a)).re=e*U a := by
    simp only [U,dite_eq_left ha,e]
    exact (h.index a ha).choose_spec
  obtain ⟨k,hk,hs⟩ := h.map.orient.2.2
  have hsign (a b : ℕ) (hab : a<b) (hb : b<r) :
      signReal ((U a:ℝ)-U b) = k * (-1) := by
    have ha := hab.trans hb
    have hx := FamilyKey.rows_member m n ha
    have hy := FamilyKey.rows_member m n hb
    have hh := hs 0 h.map.origin _ hx _ hy
    simp only [turn,h.map.fixed,sub_zero] at hh
    have ht : det (spoke a) (spoke b) < 0 := by simp [det,spoke,hab]
    have hg : det (f (spoke a)) (f (spoke b)) = (U a:ℝ)-U b := by
      rw [det,(hu _ ha).2,(hu _ hb).2,h.up hx rfl,h.up hy rfl]
      change e * (U a:ℝ) * e - e * (e * U b) = _
      linear_combination ((U a:ℝ)-U b)*he
    rw [signReal_neg.mpr ht,hg] at hh
    rw [hh,←mul_assoc,hk,one_mul]
  have hk' : k=1 ∨ k= -1 := by
    have ht : (k-1)*(k+1)=0 := by nlinarith
    rcases mul_eq_zero.mp ht with h'|h' <;> omega
  rcases hk' with h₁|h₁
  · have hm (a b : ℕ) (hab : a<b) (hb : b<r) : U a < U b := by
      have ht := hsign a b hab hb
      simpa [h₁,signReal_neg] using ht
    have hh := index_unique U (fun a ha => (hu _ ha).1) hm
    refine ⟨e,h.height,?_⟩
    intro a ha
    have hz := (hu 0 (by have := h.size;omega)).2
    rw [hh 0 (by have := h.size;omega),Nat.cast_zero,mul_zero] at hz
    rw [(hu _ ha).2,hh a ha,hz,zero_add]
  let V (a : ℕ) := r-1-U a
  have hv (a : ℕ) (ha : a<r) : V a<r := by unfold V;omega
  have hm (a b : ℕ) (hab : a<b) (hb : b<r) : V a < V b := by
    have ht : U b < U a := by
      have ht := hsign a b hab hb
      simpa [h₁,signReal_pos] using ht
    have hi := (hu a (hab.trans hb)).1
    unfold V
    omega
  have hh (a : ℕ) (ha : a<r) : (U a:ℝ) + a + 1 = r := by
    have ht := index_unique V hv hm a ha
    have hi := (hu a ha).1
    unfold V at ht
    exact_mod_cast (show U a+a+1=r by omega)
  refine ⟨-e,?_,?_⟩
  · rcases h.height with h'|h' <;> norm_num [e,h']
  intro a ha
  have hr : 0<r := by omega
  have hz := (hu 0 hr).2
  rw [Nat.cast_zero] at hz
  have ht := hh 0 hr
  rw [Nat.cast_zero] at ht
  rw [(hu _ ha).2,hz]
  linear_combination e*hh a ha - e*ht

end Rows

end OrderTypes

end Directions.Critical
