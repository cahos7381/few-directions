/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.OrientedRank

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- A translated or reflected row-rectangle identity. -/
def Quad (x y z t : ℝ) : Prop :=
  ∃ b c w : ℝ, 1/8 ≤ b ∧ b ≤ 8 ∧ 1/8 ≤ c ∧ c ≤ 8 ∧ 1/8 ≤ w ∧ w ≤ 8 ∧
    b+c = 1+w ∧ t = b*y + c*z - w*x

variable {T : Table} {g : ℕ → ℝ} {a n i j k : ℕ} {x y z t r L U H : ℝ}

theorem width_ratio (hx : 1/8 ≤ x ∧ x ≤ 1) (hy : 1/8 ≤ y ∧ y ≤ 1) :
    1/8 ≤ x/y ∧ x/y ≤ 8 := by
  have hp : 0 < y := by linarith
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

theorem Axis.quad (hg : Axis T g) (h : T.Pair a n 0 H i j) (hk : T.zone 0 i k) :
    Quad (g i) (g j) (g k) (g (T.across j k)) := by
  let d := T.v (T.y k) - T.v (T.x j)
  let b := T.v (T.y i) - T.v (T.x j)
  let c := T.v (T.y k) - T.v (T.x i)
  let w := T.v (T.y i) - T.v (T.x i)
  have hd : 0 < d := T.apart (T.left j) (T.right k)
  have hu : 1/8 ≤ d ∧ d ≤ 1 := T.width (T.left j) (T.right k)
  have hb : 1/8 ≤ b/d ∧ b/d ≤ 8 := width_ratio (T.width (T.left j) (T.right i)) hu
  have hc : 1/8 ≤ c/d ∧ c/d ≤ 8 := width_ratio (T.width (T.left i) (T.right k)) hu
  have hw : 1/8 ≤ w/d ∧ w/d ≤ 8 := width_ratio (T.width (T.left i) (T.right i)) hu
  have he : b+c=d+w := by unfold b c d w;ring
  refine ⟨b/d,c/d,w/d,hb.1,hb.2,hc.1,hc.2,hw.1,hw.2,?_,?_⟩
  · field_simp
    linarith only [he]
  have ht : d*(T.f (T.across j k)-T.f i)=b*(T.f j-T.f i)+c*(T.f k-T.f i) := h.rect hk
  obtain ⟨p,q,_,hp⟩ := hg
  rw [hp,hp,hp,hp]
  field_simp
  linarith only [congrArg (fun X => p*X) ht,congrArg (fun X => X*(p*T.f i+q)) he]

theorem Quad.shell (h : Quad x y z t) (hr : 0 ≤ r) (hl : 512*r ≤ L)
    (hx : -r ≤ x ∧ x ≤ 0) (hy : L ≤ y ∧ y ≤ U) (hz : -r ≤ z ∧ z ≤ 0) :
    L/16 ≤ t ∧ t ≤ 16*U := by
  obtain ⟨b,c,w,hb,hb',hc,hc',hw,hw',_,he⟩ := h
  have hx' := mul_le_mul_of_nonneg_right hw' (neg_nonneg.mpr hx.2)
  have hz' := mul_le_mul_of_nonneg_right hc' (neg_nonneg.mpr hz.2)
  have hx₀ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ w by linarith) hx.2
  have hz₀ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ c by linarith) hz.2
  have hy₀ : 0 ≤ y := by linarith
  constructor <;> linarith only [he,hr,hl,hx,hy,hz,hx',hz',hx₀,hz₀,
    mul_le_mul_of_nonneg_right hb hy₀,mul_le_mul_of_nonneg_right hb' hy₀]

theorem Quad.expand (h : Quad x y z t) (hL : 0 ≤ L) (hr : r ≤ U)
    (hx : -r ≤ x ∧ x ≤ 0) (hy : L ≤ y ∧ y ≤ U) (hz : L ≤ z ∧ z ≤ U) :
    (9/8)*L ≤ t ∧ t ≤ 32*U := by
  obtain ⟨b,c,w,hb,hb',hc,hc',hw,hw',hf,he⟩ := h
  have hb₀ : 0 ≤ b := by linarith
  have hc₀ : 0 ≤ c := by linarith
  have hx' := mul_le_mul_of_nonneg_right hw' (neg_nonneg.mpr hx.2)
  have hx₀ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ w by linarith) hx.2
  constructor
  · linarith only [he,hx₀,mul_le_mul_of_nonneg_left hy.1 hb₀,
      mul_le_mul_of_nonneg_left hz.1 hc₀,mul_le_mul_of_nonneg_right hw hL,
      congrArg (fun X => X*L) hf]
  linarith only [he,hr,hx',hx.1,hL,hy,hz,mul_le_mul_of_nonneg_right hb' (hL.trans hy.1),
    mul_le_mul_of_nonneg_right hc' (hL.trans hz.1)]

end Directions.BandGap.Lift.Polar
