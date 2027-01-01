/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderAxesMap
public import Odd31.Order.OrderCut

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

open Complex

variable {P Q : Finset ℂ} {f : ℂ → ℂ} {A A' B B' : Finset ℝ}
  {x y z : ℂ} {r m n : ℕ}

/-- The full trace of a line through the centre. -/
def radialTrace (P : Finset ℂ) (x : ℂ) := P.filter fun y => det x y = 0

theorem Centered.radial_card (h : Centered P Q f) (hx : x ∈ P) :
    (radialTrace P x).card = (radialTrace Q (f x)).card :=
  h.orient.filtered (fun y => det x y=0) (fun y => det (f x) y=0) (fun _ => h.radial hx)

theorem xline (hx : x.im=0) (hn : x ≠ 0) : det x y = 0 ↔ y.im=0 := by
  have he : x.re ≠ 0 := fun e => hn (Complex.ext e hx)
  simp [det,hx,he]

theorem yline (hx : x.re=0) (hn : x ≠ 0) : det x y = 0 ↔ y.re=0 := by
  have he : x.im ≠ 0 := fun e => hn (Complex.ext hx e)
  simp [det,hx,he]

theorem middle_card (ha : Pos A) (hq : ∀ z ∈ Q, 0 < z.im)
    (hx : x.im=0) (hn : x ≠ 0) : (radialTrace (Critical.model A Q) x).card = 2*A.card+1 := by
  have he : radialTrace (Critical.model A Q) x = Critical.model A ∅ := by
    ext y
    rw [radialTrace,mem_filter,xline hx hn]
    constructor
    · rintro ⟨hy,hz⟩
      rcases mem_model.mp hy with e|h|h|h|h
      · exact mem_model.mpr (Or.inl e)
      · exact mem_model.mpr (Or.inr (Or.inl h))
      · exact mem_model.mpr (Or.inr (Or.inr (Or.inl h)))
      · exact (hz.not_gt (hq y h)).elim
      have := hq _ h
      simp [hz] at this
    intro hy
    rcases mem_model.mp hy with rfl|⟨a,ha,rfl⟩|⟨a,ha,rfl⟩|h|h
    · exact ⟨origin_model ..,rfl⟩
    · exact ⟨arm_mem _ ha,by simp⟩
    · exact ⟨mem_model.mpr (Or.inr (Or.inr (Or.inl ⟨_,ha,rfl⟩))),by simp⟩
    · simp at h
    simp at h
  rw [he,model_card ha (by simp),card_empty,add_zero]

theorem shaft_size (hb : Pos B) (hx : x.re=0) (hn : x ≠ 0) :
    (radialTrace (axesModel A B) x).card = 2*B.card+1 := by
  have he : radialTrace (axesModel A B) x = axesModel ∅ B := by
    ext z
    rw [radialTrace,mem_filter,yline hx hn]
    constructor
    · rintro ⟨hz,he⟩
      exact TwoAxes.continues (Or.inl he) (TwoAxes.coordinates hz).2 (Or.inl he)
    intro hz
    obtain ⟨h₁,h₂⟩ := TwoAxes.coordinates hz
    have he : z.re=0 := by simpa [Middle] using h₁
    exact ⟨TwoAxes.continues (Or.inl he) h₂ (Or.inl he),he⟩
  rw [he,axes_card (by simp [Pos]) hb,card_empty,zero_add]

theorem axes_sizes (h : Centered (axesModel A B) (axesModel A' B') f)
    (ha : FamilyKey.Based A) (hb : Pos B) (ha' : Pos A') (hb' : Pos B') :
    (A.card=A'.card ∧ B.card=B'.card) ∨ (A.card=B'.card ∧ B.card=A'.card) := by
  have hx : (1:ℂ) ∈ axesModel A B := by simpa [axesModel] using arm_mem (shaft B) ha.one
  have hc := h.radial_card hx
  have hs := h.orient.card
  have hn := (h.ne hx).mpr one_ne_zero
  rw [axes_card ha.pos hb,axes_card ha' hb'] at hs
  change (radialTrace (Critical.model A (shaft B)) 1).card = _ at hc
  rw [middle_card ha.pos (positive_shaft hb) one_im one_ne_zero] at hc
  rcases FamilyKey.axes_case (h.orient.maps hx) with h₁|h₁
  · rw [shaft_size hb' h₁ hn] at hc
    omega
  change _ = (radialTrace (Critical.model A' (shaft B')) (f 1)).card at hc
  rw [middle_card ha' (positive_shaft hb') h₁ hn] at hc
  omega

theorem rows_no_axes (h : Centered (rowModel r m n) (axesModel A B) f)
    (hr : 2 ≤ r) (hb : 3 ≤ r ∨ 2 ≤ m+n) : False := by
  have hx := FamilyKey.rows_member m n (show 0 < r by omega)
  have hy := FamilyKey.rows_member m n (show 1 < r by omega)
  have hxy := (h.radial hx hy).not.mp (by norm_num [det,spoke])
  rcases hb with hr|hm
  · have hz := FamilyKey.rows_member m n (show 2 < r by omega)
    exact FamilyKey.axes_no_three (h.orient.maps hx) (h.orient.maps hy) (h.orient.maps hz)
      hxy ((h.radial hx hz).not.mp (by norm_num [det,spoke]))
        ((h.radial hy hz).not.mp (by norm_num [det,spoke]))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (halves m n).card by rw [halves_card];omega)
  have hz := arm_mem (row r) ha
  have hn := (Pos.halves m n _ ha).ne'
  exact FamilyKey.axes_no_three (h.orient.maps hx) (h.orient.maps hy) (h.orient.maps hz)
    hxy ((h.radial hx hz).not.mp (by simp [det,spoke,hn]))
      ((h.radial hy hz).not.mp (by simp [det,spoke,hn]))

end OrderTypes

end Directions.Critical
