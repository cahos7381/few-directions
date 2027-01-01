/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoStrip
public import Frontier.Windows.AngleUnits

/-!
# Forcing a one-sided observation from a nearby cross-contact
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles

theorem Block.ne (h : Block P X Y E F K) (hx : x ∈ X) (hy : y ∈ Y) : x ≠ y := by
  apply ne_of_apply_ne Complex.re
  rcases h.sign with hl|hr
  · exact (hl _ hx _ hy).ne
  exact (hr _ hx _ hy).ne'

theorem Block.aligned (h : Block P X Y E F K) (he : e ∈ F) (hf : f ∈ F) :
    Aligned e f := by
  obtain ⟨hx,hy⟩ := mem_product.mp (h.edges he)
  obtain ⟨hu,hv⟩ := mem_product.mp (h.edges hf)
  rcases h.sign with hl|hr
  · exact iff_of_true (hl _ hx _ hy) (hl _ hu _ hv)
  exact iff_of_false (hr _ hx _ hy).not_gt (hr _ hu _ hv).not_gt

theorem Block.cross (h : Block P X Y E F K) (hx : x ∈ X) (hy : y ∈ Y) :
    Wiring.Edge P (tick P x y) x y := ⟨h.left hx,h.right hy,h.ne hx hy,rfl⟩

theorem Block.lengths (h : Block P X Y E F K) (hx : x ∈ X) (hy : y ∈ Y) (hu : u ∈ X) :
    horizontal x u ≤ horizontal x y ∧ horizontal u y ≤ 2*horizontal x y ∧
      horizontal x y < 4*horizontal u y := by
  have hs := h.narrow _ hx _ hu _ hy
  have hr : x.re ≠ y.re := by
    rcases h.sign with hl|hr
    · exact (hl _ hx _ hy).ne
    exact (hr _ hx _ hy).ne'
  have hp := abs_pos.mpr (sub_ne_zero.mpr hr.symm)
  have h₁ := abs_sub_le y.re x.re u.re
  have h₂ := abs_sub_le y.re u.re x.re
  rw [abs_sub_comm x.re u.re] at h₁
  unfold horizontal at *
  exact ⟨by linarith,by linarith,by linarith⟩

def swing (P : Finset ℂ) (t j : ℕ) := |tilt P j - tilt P t|

theorem swing_pos (ht : t < (slopeSet P).card) (hj : j < (slopeSet P).card)
    (hne : t ≠ j) : 0 < swing P t j := by
  apply abs_pos.mpr
  apply sub_ne_zero.mpr
  rcases hne.lt_or_gt with h|h
  · exact (tilt_strict h hj).ne'
  exact (tilt_strict h ht).ne

theorem gap_value (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hu : u ∈ P)
    (hn : x ≠ u) (t : ℕ) : |gap P t x u| = horizontal x u * swing P t (tick P x u) := by
  have he : Wiring.Edge P (tick P x u) x u := ⟨hx,hu,hn,rfl⟩
  change |Angles.row P t u - Angles.row P t x| = _
  rw [row_sub,abs_level_eq (hc.re_ne hx hu hn),Complex.sub_re,swing,he.tilt_eq,mul_comm]
  rfl

theorem cross_gap (hc : Rank.Projection.Clean P) (h : Block P X Y E F K)
    (hx : x ∈ X) (hy : y ∈ Y) (hu : u ∈ X) :
    |gap P (tick P x y) x u| = horizontal u y * swing P (tick P x y) (tick P u y) := by
  have he := h.cross hx hy
  have hh := (chord_level (hc.re_ne he.fst he.snd he.ne)).mp he.tilt_eq.symm
  unfold gap
  rw [hh,abs_sub_comm]
  exact gap_value hc (h.left hu) (h.right hy) (h.ne hu hy) _

theorem Block.switched (hc : Rank.Projection.Clean P) (h : Block P X Y E F K)
    (hx : x ∈ X) (hy : y ∈ Y) (hu : u ∈ X) (hne : x ≠ u)
    (hd : tick P x u ≠ tick P x y) : tick P u y ≠ tick P x y := by
  intro ht
  have h₁ := (gap_value hc (h.left hx) (h.left hu) hne (tick P x y)).symm.trans
    (cross_gap hc h hx hy hu)
  have he : Wiring.Edge P (tick P x u) x u := ⟨h.left hx,h.left hu,hne,rfl⟩
  have h₂ := swing_pos (h.cross hx hy).bound he.bound hd.symm
  have h₃ : 0 < horizontal x u := abs_pos.mpr (sub_ne_zero.mpr (hc.re_ne he.fst he.snd hne).symm)
  rw [ht,show swing P (tick P x y) (tick P x y) = 0 by simp [swing],mul_zero] at h₁
  exact (mul_pos h₃ h₂).ne h₁.symm

theorem support_by (hc : Rank.Projection.Clean P) (h : Block P X Y E F K)
    (he : e ∈ F) (hu : u ∈ X) (hp : p ∈ X) (hne : e.1 ≠ u)
    (hb : b ≤ horizon P e u) (hr : horizon P e u ≤ R)
    (hj : j < (slopeSet P).card) (hje : time P e ≠ j)
    (ha : delta (time P e) j=A*k)
    (h₁ : swing P (time P e) (tick P u e.2) ≤ swing P (time P e) j)
    (h₂ : swing P (time P e) j ≤ swing P (time P e) (tick P p e.2))
    (hm : |place P (time P e) p-place P (time P e) e.1| ≤ (↑N:ℤ))
    (ht : 2*N+1+K ≤ c*k) : Support P X R A c k b e u := by
  obtain ⟨hx,hy⟩ := mem_product.mp (h.edges he)
  obtain ⟨hs,hv,_⟩ := h.lengths hx hy hu
  have hw := (h.lengths hx hy hp).2.2
  have hz := swing_pos (h.cross hx hy).bound hj hje
  refine ⟨hu,hne,hs,hb,hr,j,hj,ha,?_,?_⟩
  · change horizontal e.1 u * swing P (time P e) (tick P e.1 u) ≤
      8*(swing P (time P e) j/4)*horizontal e.1 e.2
    rw [←gap_value hc (h.left hx) (h.left hu) hne,time,cross_gap hc h hx hy hu]
    apply (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans
    have h₃ := mul_le_mul_of_nonneg_right hv hz.le
    unfold time horizontal at *
    linarith only [h₃]
  have hg : swing P (time P e) j/4*horizontal e.1 e.2 < |gap P (time P e) e.1 p| := by
    rw [time,cross_gap hc h hx hy hp]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
    have h₃ := mul_lt_mul_of_pos_right hw hz
    unfold time horizontal at *
    linarith only [h₃]
  obtain ⟨up,hup⟩ := short_strip hc (h.short _ he) (h.left hp) rfl hg hm
  exact ⟨up,hup.trans ht⟩

theorem intermediate {up : Bool}
    (ht : t < (slopeSet P).card) (hi : i < (slopeSet P).card)
    (hu : Side up t s) (hv : Side up t i)
    (hs : delta t s ≤ L) (hi' : L < delta t i) :
    ∃ j < (slopeSet P).card, t ≠ j ∧ delta t j=L ∧ swing P t s ≤ swing P t j ∧
      swing P t j ≤ swing P t i := by
  cases up <;> simp only [Side,Bool.false_eq_true,↓reduceIte,delta] at hu hv hs hi'
  · have hh : t-L < (slopeSet P).card := by omega
    exact ⟨t-L,hh,by omega,by unfold delta;omega,
      corridor_slope ht hh (mem_Icc.mpr ⟨by omega,by omega⟩),
      corridor_slope ht hi (mem_Icc.mpr ⟨by omega,by omega⟩)⟩
  have hh : t+L < (slopeSet P).card := by omega
  exact ⟨t+L,hh,by omega,by unfold delta;omega,
    corridor_slope ht hh (mem_Icc.mpr ⟨by omega,by omega⟩),
    corridor_slope ht hi (mem_Icc.mpr ⟨by omega,by omega⟩)⟩

end Directions.BandGap.Lift.TwoObserver
