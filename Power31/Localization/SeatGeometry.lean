/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatColor

/-!
# Quantitative geometry of the selected coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver.Selection

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z U₀ V₀ : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves
variable {α β : Type*} {z : ℂ} {r₀ w₀ : ℝ} {p₀ : ℂ → ℝ}

structure Geometry (P : Finset ℂ) (F : Finset (ℂ × ℂ)) (K : ℕ) where
  center : ℂ
  radius : ℝ
  cut : ℕ
  offset : ℝ
  height : ℂ → ℝ
  clean : Rank.Projection.Clean P
  narrow : Narrow P F K center radius
  shear : Shear P F cut offset height
  colors : Colored F height center

def geometryPrice (D K d : ℕ) := verticalPay D K (narrowPay d)*64

def geometryStart (K d : ℕ) := gridPrice d + 4*firstPay d + 16*narrowPay d*K

theorem prepare (hc : Rank.Projection.Clean P) (he : ∀ e ∈ E, Angles.Short P K e)
    (hd : Dense P d E) (hn : geometryStart K d ≤ P.card) (hd' : 0 < d) (hk : 0 < K)
    (hD : (lines P).card ≤ D*P.card) :
    ∃ F, Oriented E F ∧ Dense P (geometryPrice D K d) F ∧ Nonempty (Geometry P F K) := by
  unfold geometryStart at hn
  obtain ⟨z,r₀,G,hg,hG,hc'⟩ := narrow hc he hd (by omega) hd' (by omega)
  have hd₀ : 0 < narrowPay d := by
    unfold narrowPay secondPay firstPay gridPrice
    positivity
  obtain ⟨U,hu,hU,t,w₀,p,hh⟩ := height_selection hc hc' hG (by omega) hd₀ hk hD
  obtain ⟨F,hf,hF,h₀⟩ := colored hU p z
  exact ⟨F,hg.mono (hf.trans hu),hF,⟨⟨z,r₀,t,w₀,p,hc,hc'.mono (hf.trans hu),hh.mono hf,h₀⟩⟩⟩

theorem tilt_mono {j i : ℕ} (hi : i ≤ j) (hj : j < (slopeSet P).card) :
    tilt P i ≤ tilt P j := by
  rcases hi.eq_or_lt with rfl|hl
  · exact le_rfl
  exact (tilt_strict hl hj).le

namespace Geometry

variable (h : Geometry P F K)

def radiusAt (y : ℂ) := horizontal h.center y
def xi (x : ℂ) := dyad (h.height x)
def yi (y : ℂ) := dyad (h.radiusAt y)

theorem high (hx : x ∈ lhs F) : 2*h.offset ≤ h.height x := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact h.shear.upper _ he

theorem low (hy : y ∈ rhs F) : 0 ≤ h.height y ∧ h.height y ≤ h.offset := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  exact h.shear.lower _ he

theorem xpos (hx : x ∈ lhs F) : 0 < h.height x :=
  lt_of_lt_of_le (mul_pos (by norm_num) h.shear.positive) (h.high hx)

theorem ypos (hy : y ∈ rhs F) : 0 < h.radiusAt y := h.narrow.away hy

theorem elevation (hx : x ∈ lhs F) (hy : y ∈ rhs F) : h.height y < h.height x := by
  linarith only [h.high hx,(h.low hy).2,h.shear.positive]

theorem common_sign :
    (∀ x ∈ lhs F, ∀ y ∈ rhs F, tilt P h.cut ≤ tilt P (tick P x y)) ∨
    (∀ x ∈ lhs F, ∀ y ∈ rhs F, tilt P (tick P x y) ≤ tilt P h.cut) := by
  have hs :
      (∀ x ∈ lhs F, ∀ y ∈ rhs F, Angles.row P h.cut y < Angles.row P h.cut x) ∨
      (∀ x ∈ lhs F, ∀ y ∈ rhs F, Angles.row P h.cut x < Angles.row P h.cut y) := by
    rcases h.shear.signed with hs|hs
    · exact Or.inl fun x hx y hy => sub_pos.mp ((hs x y) ▸ sub_pos.mpr (h.elevation hx hy))
    exact Or.inr fun x hx y hy => sub_pos.mp ((hs x y) ▸ sub_pos.mpr (h.elevation hx hy))
  rcases h.narrow.signed with ht|ht <;> rcases hs with hs|hs
  · right
    intro x hx y hy
    rw [(h.narrow.edge hx hy).tilt_eq]
    exact ((level_lt_right (ht x hx y hy)).2.mp (hs x hx y hy)).le
  · left
    intro x hx y hy
    rw [(h.narrow.edge hx hy).tilt_eq]
    exact ((level_lt_right (ht x hx y hy)).1.mp (hs x hx y hy)).le
  · left
    intro x hx y hy
    rw [(h.narrow.edge hx hy).tilt_eq,slope_symm]
    exact ((level_lt_right (ht x hx y hy)).1.mp (hs x hx y hy)).le
  right
  intro x hx y hy
  rw [(h.narrow.edge hx hy).tilt_eq,slope_symm]
  exact ((level_lt_right (ht x hx y hy)).2.mp (hs x hx y hy)).le

theorem magnitude (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y) :
    |h.height x-h.height y| = horizontal x y * swing P h.cut (tick P x y) := by
  rw [←gap_value h.clean hx hy hn]
  change _ = |Angles.row P h.cut y - Angles.row P h.cut x|
  rcases h.shear.signed with hs|hs
  · rw [hs x y,abs_sub_comm]
  rw [hs x y]

theorem direction (hx : x ∈ lhs F) (hy : y ∈ rhs F) :
    h.height x ≤ 3*swing P h.cut (tick P x y)*h.radiusAt y ∧
    swing P h.cut (tick P x y)*h.radiusAt y ≤ 2*h.height x := by
  have he := h.narrow.edge hx hy
  have hm := h.magnitude he.fst he.snd he.ne
  rw [abs_of_pos (sub_pos.mpr (h.elevation hx hy))] at hm
  have h₁ : 0 ≤ swing P h.cut (tick P x y) := abs_nonneg _
  have h₂ := mul_le_mul_of_nonneg_left (h.narrow.band hx hy).1 h₁
  have h₃ := mul_le_mul_of_nonneg_left (h.narrow.band hx hy).2 h₁
  unfold radiusAt
  constructor <;> linarith only [h.high hx,(h.low hy).1,(h.low hy).2,hm,h₂,h₃,h.xpos hx]

theorem between (hx : x ∈ lhs F) (hy : y ∈ rhs F) (hu : u ∈ lhs F) (hv : v ∈ rhs F)
    (h₁ : tick P x y ≤ j) (h₂ : j ≤ tick P u v) :
    (swing P h.cut (tick P x y) ≤ swing P h.cut j ∧
      swing P h.cut j ≤ swing P h.cut (tick P u v)) ∨
    (swing P h.cut (tick P u v) ≤ swing P h.cut j ∧
      swing P h.cut j ≤ swing P h.cut (tick P x y)) := by
  have hh := (h.narrow.edge hu hv).bound
  have ha := tilt_mono h₁ (h₂.trans_lt hh)
  have hb := tilt_mono h₂ hh
  unfold swing
  rcases h.common_sign with hs|hs
  · have hp := hs x hx y hy
    rw [abs_of_nonneg (sub_nonneg.mpr hp),abs_of_nonneg (sub_nonneg.mpr (hp.trans ha)),
      abs_of_nonneg (sub_nonneg.mpr ((hp.trans ha).trans hb))]
    exact Or.inl ⟨by linarith only [ha],by linarith only [hb]⟩
  have hp := hs u hu v hv
  rw [abs_of_nonpos (sub_nonpos.mpr hp),abs_of_nonpos (sub_nonpos.mpr (hb.trans hp)),
      abs_of_nonpos (sub_nonpos.mpr ((ha.trans hb).trans hp))]
  exact Or.inr ⟨by linarith only [hb],by linarith only [ha]⟩

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
