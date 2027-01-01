/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderRelation

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

/-! A full line means an incidence with its entire trace on a point set.
The condition below may be vacuous on a singleton. All obstructions use
a pair of distinct points from the indicated trace. -/

variable {P Q : Finset ℂ} {g : ℂ → ℂ} {x y z t : ℂ}
  {r m n : ℕ} {A B : Finset ℝ}

def FullLine (P : Finset ℂ) (D : ℂ → Prop) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, D x → D y → x ≠ y → ∀ z ∈ P, (turn x y z = 0 ↔ D z)

def sideOf (t : ℂ) (k : ℤ) (x : ℂ) : Prop := signReal (det t x) = k

def remnant (x y z : ℂ) : Prop := z ≠ 0 ∧ turn x y z ≠ 0

structure Guard (P : Finset ℂ) : Prop where
  triple : ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, det x y ≠ 0 ∧ det x z ≠ 0 ∧ det y z ≠ 0
  sliced : ∀ t ∈ P, t ≠ 0 →
    ¬(FullLine P (sideOf t 1) ∧ FullLine P (sideOf t (-1)))
  hollow : ∃ x ∈ P, x ≠ 0 ∧ ∀ y ∈ P, det x y ≠ 0 → ¬FullLine P (remnant x y)

theorem line_pull (h : Oriented P Q g) {D E : ℂ → Prop} (he : FullLine Q E)
    (hd : ∀ z ∈ P, D z ↔ E (g z)) : FullLine P D := by
  intro a ha b hb ha' hb' hn c hc
  rw [h.zero ha hb hc,hd c hc]
  exact he _ (h.maps ha) _ (h.maps hb) ((hd _ ha).mp ha') ((hd _ hb).mp hb')
    ((h.1.ne_iff ha hb).mpr hn) _ (h.maps hc)

theorem level_iff (h : x.im = y.im) (hn : x ≠ y) :
    turn x y z = 0 ↔ z.im = x.im := by
  have hr : y.re - x.re ≠ 0 := sub_ne_zero.mpr (fun e => hn (Complex.ext e.symm h))
  simp only [turn,det,Complex.sub_re,Complex.sub_im,←h,sub_self,zero_mul,sub_zero,
    mul_eq_zero,sub_eq_zero,or_iff_right (sub_ne_zero.mp hr)]

theorem horizontal (P : Finset ℂ) (u : ℝ) : FullLine P (fun x => x.im = u) := by
  intro a _ b _ ha hb hn c _
  rw [level_iff (ha.trans hb.symm) hn,ha]

theorem Guard.not_axes (hh : Guard P) (h : Centered P (axesModel A B) g) : False := by
  obtain ⟨x,hx,y,hy,z,hz,ha,hb,hc⟩ := hh.triple
  exact FamilyKey.axes_no_three (h.orient.maps hx) (h.orient.maps hy) (h.orient.maps hz)
    ((h.radial hx hy).not.mp ha) ((h.radial hx hz).not.mp hb) ((h.radial hy hz).not.mp hc)

theorem row_y (hz : z ∈ rowModel r m n) : z.im = 0 ∨ z.im = 1 ∨ z.im = -1 := by
  rcases eq_or_ne z.im 0 with h|h
  · exact Or.inl h
  exact Or.inr ((abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (FamilyKey.outside hz h).1)

theorem row_side {a : ℝ} (ha : 0 < a) {k : ℤ} (hk : k*k=1) (hz : z ∈ rowModel r m n) :
    signReal (det (a • (1:ℂ)) z) = k ↔ z.im = k := by
  have hh : k=1 ∨ k= -1 := by
    have h : (k-1)*(k+1)=0 := by nlinarith
    rcases mul_eq_zero.mp h with h|h <;> omega
  have he : det (a • (1:ℂ)) z = a*z.im := by simp [det]
  rw [he,sign_mul,signReal_pos.mpr ha,one_mul]
  rcases hh with rfl|rfl
  · rw [signReal_pos]
    rcases row_y hz with he|he|he <;> norm_num [he]
  rw [signReal_neg]
  rcases row_y hz with he|he|he <;> norm_num [he]

theorem Centered.full_rows (h : Centered P (rowModel r m n) g) (ht : t ∈ P)
    {a : ℝ} (ha : 0 < a) (he : g t = a • (1:ℂ)) {k : ℤ} (hk : k*k = 1) :
    FullLine P (sideOf t k) := by
  obtain ⟨s,hs,ho⟩ := h.orient.2.2
  apply line_pull h.orient (horizontal _ (↑(s*k) : ℝ))
  intro z hz
  have hf := ho 0 h.origin t ht z hz
  simp only [turn,h.fixed,sub_zero,he] at hf
  have hl : (s*k)*(s*k)=1 := by rw [mul_mul_mul_comm,hs,hk,mul_one]
  rw [sideOf,hf,←row_side ha hl (h.orient.maps hz)]
  constructor
  · intro hu
    rw [←hu,←mul_assoc,hs,one_mul]
  intro hu
  rw [hu,←mul_assoc,hs,one_mul]

theorem empty_y (hz : z ∈ rowModel r 0 0) (hn : z ≠ 0) : z.im = 1 ∨ z.im = -1 := by
  rcases mem_model.mp hz with he|⟨a,ha,_⟩|⟨a,ha,_⟩|ht|ht
  · exact (hn he).elim
  · simp [halves] at ha
  · simp [halves] at ha
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact Or.inl rfl
  obtain ⟨i,_,he⟩ := mem_image.mp ht
  rw [neg_eq_iff_eq_neg.mp he.symm]
  exact Or.inr rfl

theorem row_companion (hr : 2 ≤ r) (hx : x.im = 1 ∨ x.im = -1) :
    ∃ y ∈ rowModel r m n, x.im = y.im ∧ det x y ≠ 0 := by
  have ht : ∃ i : ℕ, i < r ∧ det x (spoke i) ≠ 0 := by
    by_cases he : x.re=0
    · refine ⟨1,by omega,?_⟩
      rcases hx with h|h <;> norm_num [det,spoke,h,he]
    exact ⟨0,by omega,by simpa [det,spoke] using he⟩
  obtain ⟨i,hi,he⟩ := ht
  have hy := FamilyKey.rows_member m n hi
  rcases hx with hx|hx
  · exact ⟨_,hy,hx,he⟩
  exact ⟨_,neg_doubled hy,hx,by rw [det_neg_right];exact neg_ne_zero.mpr he⟩

theorem Guard.not_empty_rows (hh : Guard P) (h : Centered P (rowModel r 0 0) g)
    (hr : 2 ≤ r) : False := by
  obtain ⟨x,hx,hn,hs⟩ := hh.hollow
  have hy := empty_y (h.orient.maps hx) ((h.ne hx).mpr hn)
  obtain ⟨v,hv,he,hv'⟩ := row_companion (m:=0) (n:=0) hr hy
  obtain ⟨y,hy',rfl⟩ := h.orient.onto hv
  have hd : g x ≠ g y := by intro e;rw [e,det_self] at hv';contradiction
  apply hs y hy' ((h.radial hx hy').not.mpr hv')
  apply line_pull h.orient (horizontal _ (-(g x).im))
  intro z hz
  rw [remnant,←h.ne hz,ne_eq (turn x y z),h.orient.zero hx hy' hz,level_iff he hd]
  by_cases e : g z=0
  · rcases hy with u|u <;> norm_num [e,u]
  rcases empty_y (h.orient.maps hz) e with u|u <;>
    rcases hy with v|v <;> norm_num [e,u,v]

theorem Guard.not_rows (hh : Guard P) (h : Centered P (rowModel r m n) g)
    (hr : 2 ≤ r) : False := by
  by_cases hk : m+n=0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hk
    exact hh.not_empty_rows h hr
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (halves m n).card by rw [halves_card];omega)
  have ht := Pos.halves m n a ha
  obtain ⟨t,hm,he⟩ := h.orient.onto (arm_mem (row r) ha)
  apply hh.sliced t hm
  · exact (h.ne hm).mp (by rw [he];exact smul_ne_zero ht.ne' one_ne_zero)
  exact ⟨h.full_rows hm ht he (by decide),h.full_rows hm ht he (by decide)⟩

theorem Guard.not_family (hh : Guard P) (hp : Critical P) (hf : ¬ FourFamilies P)
    (hb : Balanced P 0) (k : FamilyKey) (ho : SameOrder P k.model) : False := by
  obtain ⟨g,h⟩ := centered hp hb k.balanced ho
  cases k with
  | pencil => exact hh.not_axes h
  | cross => exact hh.not_axes h
  | rows _ _ _ hr _ => exact hh.not_rows h hr
  | polygon s hs =>
    have hk : Balanced (insert 0 (roots (2*s))) 0 := (FamilyKey.polygon s hs).balanced
    have he := FamilyKey.polygon_model hs
    have hg := (polygon_iff_erase he.critical hk).mp he
    exact hf (Or.inr ((polygon_iff_erase hp hb).mpr (h.general hg)))

end OrderTypes

end Directions.Critical
