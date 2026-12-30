module

public import Lift30.Flows.AnchorBounds

/-! # One tangent gauge for six anchors and three simultaneous targets -/

@[expose] public section

noncomputable section
namespace Lift30

variable {I : Type*}

/-- A chosen six-tuple. The position y is in the coordinates of the boxes. -/
structure MarkFrame (v y A B : I → ℝ) (w : Fin 6 → ℝ) (f : Fin 6 → I)
    (h g H : ℝ) : Prop where
  centers : SixCenters h g w
  speeds : Function.Injective v
  bounded : ∀ p, |v p| ≤ 1
  box : ∀ i, InBox h g (w i) (v (f i)) (y (f i))
  edges : ∀ i j, i ≠ j → EdgeBound v y A B H (f i) (f j)

/-- Three labels rigidly locate a specified target. -/
def Tethered (v y A B : I → ℝ) (f : Fin 6 → I) (H : ℝ) (p : I) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∀ l, l = i ∨ l = j ∨ l = k →
      EdgeBound v y A B H p (f l) ∧ |secTime v y p (f l)| ≤ 1

variable {v u y A B : I → ℝ} {w : Fin 6 → ℝ} {f : Fin 6 → I}
    {h g H Z t : ℝ} {i j k : Fin 6} {p q r : I}

namespace MarkFrame

variable (D : MarkFrame v y A B w f h g H)
include D

theorem gap (hij : i ≠ j) : g ≤ |v (f i)-v (f j)| :=
  D.centers.gap hij (D.box i) (D.box j)

theorem slope (hij : i ≠ j) : |secTime v y (f i) (f j)| ≤ 1 :=
  InteriorTime.abs_le_one D.centers.scale.pos
    (D.centers.scale.mutual_time (D.centers.near (D.bounded _) (D.box i))
      (D.centers.near (D.bounded _) (D.box j)) (D.gap hij))

theorem angles (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    g/128 < |secTime v y (f i) (f j) - secTime v y (f i) (f k)| :=
  D.centers.triple_gap hij hik hjk (D.bounded _) (D.bounded _) (D.bounded _)
    (D.box i) (D.box j) (D.box k)

/-- The first and second anchors are normalized once. Their bounds cost
at most 2H, including the remaining position mark. -/
theorem first_two (hH : 0 ≤ H) :
    MarkBound (gaugeA v A (f 0) (f 1)) (gaugeB v y A B (f 0) (f 1)) (2*H) (f 0) ∧
    MarkBound (gaugeA v A (f 0) (f 1)) (gaugeB v y A B (f 0) (f 1)) (2*H) (f 1) := by
  obtain ⟨ha,hb⟩ := gauge_left v y A B (f 0) (f 1)
  have hd := D.gap (by decide : (0:Fin 6) ≠ 1)
  have hc := gauge_right A (sub_ne_zero.mp (abs_pos.mp (D.centers.scale.pos.trans_le hd)))
  have he := (D.edges 1 0 (by decide)).gauge D.speeds (f 0) (f 1)
  unfold EdgeBound markEdge at he
  rw [ha,hb,hc,sub_zero,sub_zero,mul_zero,sub_zero] at he
  unfold MarkBound
  rw [ha,hb,hc,abs_zero]
  exact ⟨⟨by positivity,by positivity⟩,by positivity,he⟩

theorem anchor (hH : 0 ≤ H) (i : Fin 6) :
    MarkBound (gaugeA v A (f 0) (f 1)) (gaugeB v y A B (f 0) (f 1))
      (3*lineCost g*H) (f i) := by
  have hg := D.centers.scale.pos
  obtain ⟨h₀,h₁⟩ := D.first_two hH
  have hcost : 2*H ≤ 3*lineCost g*H := by
    apply mul_le_mul_of_nonneg_right _ hH
    have hpos : 0 < 4/angleGap g := div_pos (by norm_num) (angleGap_pos hg)
    unfold lineCost
    linarith
  by_cases hi : i = 0
  · rw [hi]
    exact ⟨h₀.1.trans hcost,h₀.2.trans hcost⟩
  by_cases hj : i = 1
  · rw [hj]
    exact ⟨h₁.1.trans hcost,h₁.2.trans hcost⟩
  have hgap := D.angles hi hj (by decide)
  have hsmall : angleGap g ≤ g/128 := by
    unfold angleGap
    linarith only [hg,D.centers.scale.square]
  rw [show 3*lineCost g*H = lineCost g*(H+2*H) by ring]
  exact marks_two_anchors hg h₀ h₁ ((D.edges _ _ hi).gauge D.speeds _ _)
    ((D.edges _ _ hj).gauge D.speeds _ _) (D.slope hi) (D.slope hj)
    (hsmall.trans hgap.le)

theorem target (hH : 0 ≤ H) (hp : Tethered v y A B f H p) :
    MarkBound (gaugeA v A (f 0) (f 1)) (gaugeB v y A B (f 0) (f 1))
      (targetCost g*H) p := by
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := hp
  obtain ⟨hei,hsi⟩ := he i (.inl rfl)
  obtain ⟨hej,hsj⟩ := he j (.inr (.inl rfl))
  obtain ⟨hek,hsk⟩ := he k (.inr (.inr rfl))
  have hvel : ∀ a b, |v a-v b| ≤ 2 := by
    intro a b
    linarith only [abs_sub (v a) (v b),D.bounded a,D.bounded b]
  rw [show targetCost g*H = lineCost g*(H+3*lineCost g*H) by unfold targetCost; ring]
  exact marks_three_anchors D.speeds D.centers.scale.pos (D.gap hij) (D.gap hik)
    (hvel _ _) (hvel _ _) (D.angles hij hik hjk)
    (D.anchor hH i) (D.anchor hH j) (D.anchor hH k)
    (hei.gauge D.speeds _ _) (hej.gauge D.speeds _ _) (hek.gauge D.speeds _ _)
    hsi hsj hsk

end MarkFrame

def TargetLevel (v y : I → ℝ) (h g : ℝ) (p : I) : Prop :=
  y p = v p ∨ |y p-h| ≤ g/16

/-- Three simultaneous targets cost at most twice the per-particle bad
neighbor bound. Including a repeated target is permitted. -/
theorem SixCenters.mark_frame (D : SixCenters h g w)
    (hv : Function.Injective v) (hb : ∀ a, |v a| ≤ 1)
    (C : Fin 6 → Finset I)
    (hC : ∀ i, ∀ a ∈ C i, InBox h g (w i) (v a) (display u Z t a))
    (hp : TargetLevel v (display u Z t) h g p)
    (hq : TargetLevel v (display u Z t) h g q)
    (hr : TargetLevel v (display u Z t) h g r)
    (F : I → Finset I) (m : ℕ) (hbad : ∀ a, (F a).card ≤ m)
    (hsize : ∀ i, 16*m < (C i).card)
    (he : ∀ a b, a ≠ b → FrameWindow v u g t a b → b ∉ F a →
      EdgeBound v (display u Z t) A B H a b) :
    ∃ f : Fin 6 → I, MarkFrame v (display u Z t) A B w f h g H ∧
      Tethered v (display u Z t) A B f H p ∧ Tethered v (display u Z t) A B f H q ∧
      Tethered v (display u Z t) A B f H r := by
  classical
  let F' := fun a => F a ∪ F r
  have hF : ∀ a, (F' a).card ≤ m+m := fun a =>
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hbad a) (hbad r))
  have hs : ∀ i, (Fintype.card (Fin 6)+2)*(m+m) < (C i).card := by
    intro i
    rw [Fintype.card_fin,show (6+2)*(m+m) = 16*m by ring]
    exact hsize i
  have hgeom := D.geometry hb hC hp hq
  let R := EdgeBound v (display u Z t) A B H
  have hg : ∀ i j, i ≠ j → ∀ a ∈ C i, ∀ b ∈ C j, b ∉ F' a → R a b := by
    intro i j hij a ha b hb' hF'
    obtain ⟨hne,hw⟩ := hgeom.pairwise i j hij a ha b hb'
    exact he a b hne hw (fun hm => hF' (Finset.mem_union.mpr (.inl hm)))
  obtain ⟨f,hf,hedge⟩ := select_anchors p q C F' (m+m) R
    (fun {_ _} h => EdgeBound.symm h) hF hs hg
  have tether : ∀ z, TargetLevel v (display u Z t) h g z → (∀ i, f i ∉ F z) →
      Tethered v (display u Z t) A B f H z := by
    intro z hz hz'
    obtain ⟨i,j,k,hij,hik,hjk,hop⟩ := D.opposite hb hC hz
    refine ⟨i,j,k,hij,hik,hjk,?_⟩
    intro l hl
    obtain ⟨hne,hw⟩ := hop l hl _ (hf l).1
    refine ⟨he _ _ hne hw (hz' l),?_⟩
    rw [display_sec]
    exact hw.2.abs_le_one D.scale.pos
  exact ⟨f,⟨D,hv,hb,fun i => hC i _ (hf i).1,hedge⟩,
    tether p hp (fun i hm => (hf i).2.1 (Finset.mem_union.mpr (.inl hm))),
    tether q hq (fun i hm => (hf i).2.2 (Finset.mem_union.mpr (.inl hm))),
    tether r hr (fun i hm => (hf i).2.1 (Finset.mem_union.mpr (.inr hm)))⟩

end Lift30
