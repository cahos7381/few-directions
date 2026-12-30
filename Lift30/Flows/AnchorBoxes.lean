module

public import Lift30.Flows.AnchorArc

/-! # Six separated rectangular boxes and their secant windows -/

@[expose] public section

noncomputable section
namespace Lift30

variable {I J : Type*}

structure SixCenters (h g : ℝ) (w : Fin 6 → ℝ) : Prop where
  scale : ArcScale h g
  bounded : ∀ i, |w i| ≤ 1
  separated : ∀ i j, i ≠ j → 3*g ≤ |w i-w j|
  left : ∀ i, i.val < 3 → w i ≤ h-2*g
  right : ∀ i, 3 ≤ i.val → h+2*g ≤ w i

/-- Closed inner rectangles can be replaced by smaller open rectangles
when counting candidates by weak convergence. -/
def InBox (h g w v y : ℝ) : Prop :=
  |v-w| ≤ g^2/4096 ∧ |y-anchorArc h w| ≤ g^2/4096

def display (u : I → ℝ) (Z t : ℝ) (i : I) : ℝ := (u i-Z)/t

def FrameWindow (v u : I → ℝ) (g t : ℝ) (i j : I) : Prop :=
  g ≤ |v i-v j| ∧ InteriorTime g (secTime v u i j / t)

variable {h g t Z : ℝ} {w : Fin 6 → ℝ} {v u : I → ℝ} {p q : I}
    {C : Fin 6 → Finset I} {i j k : Fin 6} {a b c x y r : ℝ}

theorem display_sec (u v : I → ℝ) (Z t : ℝ) (p q : I) :
    secTime v (display u Z t) p q = secTime v u p q / t := by
  unfold secTime display
  rw [← sub_div,sub_sub_sub_cancel_right,div_right_comm]

theorem FrameWindow.smaller (hg : 0 < g) (ht : t ≠ 0) (hf : FrameWindow v u g t p q) :
    |secTime v u p q| < |t| := by
  have e := InteriorTime.smaller ht hg hf.2
  rwa [mul_div_cancel₀ _ ht] at e

namespace SixCenters

variable (H : SixCenters h g w)
include H

theorem near (hv : |a| ≤ 1) (ha : InBox h g (w i) a x) : NearArc h g a x :=
  nearArc_of_box H.scale.center hv (H.bounded i) ha.1 ha.2

theorem gap (hij : i ≠ j)
    (ha : InBox h g (w i) a x) (hb : InBox h g (w j) b y) : g ≤ |a-b| := by
  have h₁ := abs_sub_le (w i) a (w j)
  rw [abs_sub_comm (w i) a] at h₁
  linarith only [h₁,abs_sub_le a b (w j),ha.1,hb.1,H.separated i j hij,
    H.scale.square,H.scale.pos]

theorem right_gap (hi : 3 ≤ i.val) (ha : InBox h g (w i) a x) : h+g ≤ a := by
  linarith only [H.right i hi,(abs_le.mp ha.1).1,H.scale.pos,H.scale.square]

theorem left_gap (hi : i.val < 3) (ha : InBox h g (w i) a x) : a ≤ h-g := by
  linarith only [H.left i hi,(abs_le.mp ha.1).2,H.scale.pos,H.scale.square]

theorem triple_gap (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k)
    (hva : |a| ≤ 1) (hvb : |b| ≤ 1) (hvc : |c| ≤ 1)
    (ha : InBox h g (w i) a x) (hb : InBox h g (w j) b y)
    (hc : InBox h g (w k) c r) :
    g/128 < |(x-y)/(a-b) - (x-r)/(a-c)| :=
  arc_slope_gap H.scale.pos (H.near hva ha) (H.near hvb hb) (H.near hvc hc)
    (H.gap hi ha hb) (H.gap hj ha hc) (H.gap hk hb hc)

theorem opposite (hv : ∀ a, |v a| ≤ 1)
    (hC : ∀ i, ∀ a ∈ C i, InBox h g (w i) (v a) (display u Z t a))
    (hp : display u Z t p = v p ∨ |display u Z t p-h| ≤ g/16) :
    OppositePools C (FrameWindow v u g t) p := by
  rcases le_total (v p) h with hs | hs
  · refine ⟨3,4,5,by decide,by decide,by decide,?_⟩
    intro l hl a ha
    have h₀ : 3 ≤ l.val := by rcases hl with rfl | rfl | rfl <;> decide
    have h₁ := H.right_gap h₀ (hC l a ha)
    obtain ⟨hne,hI⟩ := H.scale.opposite_upper (H.near (hv a) (hC l a ha)) h₁ (hv p) hs hp
    refine ⟨fun he => hne (congrArg v he),?_,?_⟩
    · linarith only [h₁,hs,neg_le_abs (v p-v a)]
    · rw [← display_sec u v Z]; exact hI
  · refine ⟨0,1,2,by decide,by decide,by decide,?_⟩
    intro l hl a ha
    have h₀ : l.val < 3 := by rcases hl with rfl | rfl | rfl <;> decide
    have h₁ := H.left_gap h₀ (hC l a ha)
    obtain ⟨hne,hI⟩ := H.scale.opposite_lower (H.near (hv a) (hC l a ha)) h₁ (hv p) hs hp
    refine ⟨fun he => hne (congrArg v he),?_,?_⟩
    · linarith only [h₁,hs,le_abs_self (v p-v a)]
    · rw [← display_sec u v Z]; exact hI

theorem geometry (hv : ∀ a, |v a| ≤ 1)
    (hC : ∀ i, ∀ a ∈ C i, InBox h g (w i) (v a) (display u Z t a))
    (hp : display u Z t p = v p ∨ |display u Z t p-h| ≤ g/16)
    (hq : display u Z t q = v q ∨ |display u Z t q-h| ≤ g/16) :
    PoolGeometry v u C (FrameWindow v u g t) p q := by
  refine ⟨?_,?_,H.opposite hv hC hp,H.opposite hv hC hq⟩
  · intro i j hij a ha b hb
    have hgap := H.gap hij (hC i a ha) (hC j b hb)
    refine ⟨?_,hgap,?_⟩
    · intro he
      have hpos := H.scale.pos.trans_le hgap
      simp [he] at hpos
    · rw [← display_sec u v Z]
      exact H.scale.mutual_time (H.near (hv a) (hC i a ha)) (H.near (hv b) (hC j b hb)) hgap
  · intro i j k hij hik hjk a ha b hb c hc he
    have hgap : g/128 < |secTime v (display u Z t) a b - secTime v (display u Z t) a c| :=
      H.triple_gap hij hik hjk (hv a) (hv b) (hv c) (hC i a ha) (hC j b hb) (hC k c hc)
    rw [display_sec,display_sec,he,sub_self,abs_zero] at hgap
    linarith only [hgap,H.scale.pos]

end SixCenters

end Lift30
