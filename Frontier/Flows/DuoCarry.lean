/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoTrim

/-!
# Mixed rectangles with no short layout concentrate on a general-position conic
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands _root_.Directions.BandGap.Lift.Duo

variable {P : Flow Ω} {ω : Ω} {N R J T H q C : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y u v : ℤ} {X Y I : Finset ℤ} {E : Finset (ℤ × ℤ)} {A : Finset ℝ}


open Observers

theorem cap_of_speed {B : ℕ} {bad : ℤ → Prop} {b : ℝ}
    (hy : Y ⊆ Tail.axis N) (hy' : ∀ y ∈ Y, P.speed ω y=b)
    (hb : ∀ i, bad i → ¬P.LongLine ω Q N B i) :
    LineBound ((Y.filter bad).image Q) B := by
  apply (P.part_cap ω Q N B b hb).mono
  apply image_mono
  intro y hy''
  obtain ⟨hy'',h₀⟩ := mem_filter.mp hy''
  exact mem_filter.mpr ⟨hy hy'',hy' y hy'',h₀⟩

theorem trim_trace (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (ha : ∀ i, P.speed ω i ∈ A) (q : ℕ) :
    ∃ H C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {N J : ℕ} {X Y : Finset ℤ} {Z : Finset ℂ}
      {E : Finset (ℤ × ℤ)} {Q D : ℤ → ℂ} {G : Set ℂ} {a b : ℝ},
      N ≤ n → P.RayPlot ω J N Q D G → P.Faithful ω Q N →
      X ⊆ Tail.axis N → Y ⊆ Tail.axis N → (∀ x ∈ X, P.speed ω x=a) →
      (∀ y ∈ Y, P.speed ω y=b) → E ⊆ X ×ˢ Y → E ⊆ P.exchanges ω N n →
      (Tail.axis N).image Q ⊆ Z → n^2 ≤ q*E.card → (∀ p ∈ E, ¬P.Duo ω Q N H p.1 p.2) →
      ∃ U, Full Z U ∧ General U ∧ n ≤ C*(Y.image Q ∩ U).card := by
  obtain ⟨C,_,hc⟩ := inverse_window hd hs he ha (4*q)
  obtain ⟨H,hm⟩ := many_trim hd hs he ha q C
  refine ⟨H,C,?_⟩
  filter_upwards [hm,hc,eventually_ge_atTop (C+1),eventually_gt_atTop (11*C)] with n hn hi hC ht
  intro N J X Y Z E Q D G a b hN hp hf hx hy hx' hy' hXY hE hz hq hh
  let B := n/(C+1)
  let F := P.trim ω Q N B E
  let W := Y.filter fun y => ¬P.LongLine ω Q N B y
  have hw : W ⊆ Y := filter_subset _ _
  have hF : F ⊆ E := filter_subset _ _
  have hF' : F ⊆ X ×ˢ W := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hXY (hF hp))
    exact mem_product.mpr ⟨h₁,mem_filter.mpr ⟨h₂,(mem_filter.mp hp).2.1⟩⟩
  have hb : LineBound (W.image Q) B := by
    convert! cap_of_speed (Q:=Q) (B:=B) (bad:=fun j => ¬P.LongLine ω Q N B j) hy hy' (fun _ h => h) using 1
    congr! 2
  have hcut := (fair_cut C hC).1
  have hg := hi hN hp hx (hw.trans hy) hF' (hF.trans hE) (hn hN hp hf hE hq hh) hb hcut
  rcases hg.trace ((image_mono _ (hw.trans hy)).trans hz) ht with ⟨d,h⟩|⟨U,hu,hg',h'⟩
  · have hv : ∀ p ∈ F, P.speed ω p.1=a ∧ P.speed ω p.2=b := by
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp (hXY (hF hp))
      exact ⟨hx' _ h₁,hy' _ h₂⟩
    have h₀ : 0 < B := (Nat.le_div_iff_mul_le (Nat.succ_pos C)).mpr (by simpa)
    have hpar := parallel_crowd (Q:=Q) (d:=d) (hF.trans hE) hv
      (fun _ h => (mem_filter.mp h).2.2) h₀
    exact False.elim (hcut.not_ge (h.trans (Nat.mul_le_mul_left _ hpar.le)))
  exact ⟨U,hu,hg',h'.trans (Nat.mul_le_mul_left _ (card_le_card
    (inter_subset_inter (image_mono _ hw) (Subset.refl _))))⟩

theorem carry_uncovered (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (ha : ∀ i, P.speed ω i ∈ A) (q r : ℕ) :
    ∃ H : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {N J : ℕ} {X Y : Finset ℤ} {Z : Finset ℂ}
      {E : Finset (ℤ × ℤ)} {Q D : ℤ → ℂ} {G : Set ℂ} {a b : ℝ},
      N ≤ n → P.RayPlot ω J N Q D G → P.Faithful ω Q N →
      X ⊆ Tail.axis N → Y ⊆ Tail.axis N → (∀ x ∈ X, P.speed ω x=a) →
      (∀ y ∈ Y, P.speed ω y=b) → E ⊆ X ×ˢ Y → X ×ˢ Y ⊆ P.exchanges ω N n →
      (Tail.axis N).image Q ⊆ Z → n^2 ≤ q*E.card → (∀ p ∈ E, ¬P.Duo ω Q N H p.1 p.2) →
      ∃ U, Full Z U ∧ General U ∧ r*((X ∪ Y).image Q \ U).card < n := by
  obtain ⟨H,C,hC⟩ := trim_trace hd hs he ha q
  refine ⟨H,?_⟩
  filter_upwards [hC,joint_absorb hd hs he ha r (3*q) C,eventually_gt_atTop 0] with n hn hi ht
  intro N J X Y Z E Q D G a b hN hp hf hx hy hx' hy' hXY hE hz hq hh
  obtain ⟨U,hu,hg,hc⟩ := hn hN hp hf hx hy hx' hy' hXY (hXY.trans hE) hz hq hh
  have hv : n ≤ 3*q*X.card := by
    apply Nat.le_of_mul_le_mul_right _ ht
    have hy'' := (card_le_card hy).trans
      (show (Tail.axis N).card ≤ 3*n by rw [Tail.size_axis];omega)
    calc
      _ = n^2 := by ring
      _ ≤ q*(X ×ˢ Y).card := hq.trans (Nat.mul_le_mul_left _ (card_le_card hXY))
      _ ≤ q*(X.card*(3*n)) := by rw [card_product];gcongr
      _ = _ := by ring
  exact ⟨U,hu,hg,hi hN hp hx hy hE hz hu hg hv hc⟩

end Flow

end Directions.BandGap.Lift.Rank.Wild
