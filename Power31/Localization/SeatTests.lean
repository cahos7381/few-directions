/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatSum

/-!
# Converting a supported observation to a signed spacing test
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

variable {β₀ : ℤ} {ε Λ : ℝ} {ω : ℕ → ℝ}

def widthOf (P : Finset ℂ) (m : ℕ) (up : Bool) (t : ℕ) :=
  swing P t (if up then t+m else t-m)/8

def signOf (up : Bool) : ℝ := if up then 1 else -1

theorem sign_abs (up : Bool) : |signOf up|=1 := by cases up <;> norm_num [signOf]

theorem sample (ht : t < (slopeSet P).card) (hj : j < (slopeSet P).card)
    (hm : 0 < m) (hh : delta t j=m) :
    ∃ up, widthOf P m up t=swing P t j/8 ∧ 0 < widthOf P m up t := by
  unfold delta at hh
  rcases lt_trichotomy t j with h|h|h
  · have ha : t+m=j := by omega
    have hb : tilt P j ≠ tilt P t := (tilt_strict h hj).ne'
    refine ⟨true,?_,?_⟩
    · simp [widthOf,ha]
    simp only [widthOf,ite_true,ha,swing]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hb)) (by norm_num)
  · omega
  have ha : t-m=j := by omega
  have hb : tilt P j ≠ tilt P t := (tilt_strict h ht).ne
  refine ⟨false,?_,?_⟩
  · simp [widthOf,ha]
  simp only [widthOf,Bool.false_eq_true,ite_false,ha,swing]
  exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hb)) (by norm_num)

theorem strip_gap (up : Bool) (hs : 0 < ω (label P e))
    (hw : ω (label P e)=swing P (label P e) j/8)
    (hg : (strip P (label P e) e.1 (swing P (label P e) j/4*horizontal e.1 e.2) up).card ≤ M) :
    OneSide.Gap P ω M (signOf up) e := by
  refine ⟨hs,le_trans (card_le_card ?_) hg⟩
  intro z hz
  obtain ⟨hz,h₁,h₂⟩ := mem_filter.mp hz
  rw [hw] at h₂
  refine mem_filter.mpr ⟨hz,?_⟩
  cases up <;> simp only [Angles.reach,Complex.sub_re,signOf,Bool.false_eq_true,ite_false,
    ite_true,one_mul,neg_mul,Angles.row,gap,horizontal] at h₁ h₂ ⊢ <;>
    constructor <;> linarith only [h₁,h₂]

theorem length_eq : length P (e.1,u) e.2 = horizon P e u := by
  unfold length horizon delta
  dsimp only
  omega

def Affordable (P : Finset ℂ) (Λ : ℝ) (e : ℂ × ℂ) (u : ℂ) :=
  (length P (e.1,u) e.2:ℝ)*Angles.reach e.1 u ≤ Λ*Angles.reach e.1 e.2

def Fault (P X : Finset ℂ) (R A c k b : ℕ) (Λ : ℝ) (e : ℂ × ℂ) :=
  ∃ u, Support P X R A c k b e u ∧ ¬Affordable P Λ e u

theorem fault_test (he : e ∈ P.offDiag) (hx : X ⊆ P) (hr : R ≤ W)
    (ha : 0 < A) (hk : 0 < k) (hf : Fault P X R A c k b Λ e) :
    ∃ z : Bool × Bool,
      OneSide.Gap P (widthOf P (A*k) z.1) (c*k) (signOf z.2) e ∧
      Limited P W Λ (widthOf P (A*k) z.1) e := by
  obtain ⟨u,⟨hu,hn,hs,_,hh,j,hj,ht,h₁,up,h₂⟩,hf⟩ := hf
  obtain ⟨side,hw,hpos⟩ := sample (Angles.label_bound he) hj (Nat.mul_pos ha hk) ht
  refine ⟨(side,up),strip_gap up hpos hw h₂,u,hx hu,hn,hs,?_,le_of_not_ge hf,?_⟩
  · dsimp only
    rw [hw,abs_sub_comm]
    unfold swing label Angles.reach
    simp only [Complex.sub_re]
    unfold horizontal at h₁
    linarith only [h₁]
  rw [length_eq]
  exact hh.trans hr

end Directions.BandGap.Lift.TwoObserver.Selection
