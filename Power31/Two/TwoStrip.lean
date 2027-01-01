/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoPrune

/-!
# A projection strip paid by a single rank displacement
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

theorem before_level (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P)
    (he : Wiring.Edge P t u v) (h : level (tilt P t) x < level (tilt P t) y) :
    place P t x < place P t y := by
  apply (SpanCount.order hc hx hy).mpr
  have hn : x ≠ y := ne_of_apply_ne _ h.ne
  rw [he.tilt_eq] at h
  rcases lt_or_gt_of_ne (hc.re_ne hx hy hn) with hr|hr
  · exact Or.inl ⟨hr,he.at_tick ▸ Grid.rank_mono (slopeSet P) ((level_lt_right hr).1.mp h).le⟩
  have hxy : Wiring.Edge P (tick P y x) y x := ⟨hy,hx,hn.symm,rfl⟩
  have hu := Grid.rank_strict hxy.mem ((level_lt_right hr).2.mp h)
  change tick P y x < tick P u v at hu
  rw [he.at_tick] at hu
  exact Or.inr ⟨hr,(tick_symm P x y).trans_lt hu⟩

theorem visible_code (hh : x.re ≠ y.re) : wrap (slope x y) = code (y-x) := by
  rcases lt_or_gt_of_ne hh with h|h
  · exact slope_code h
  rw [slope_symm,code_sub_swap]
  exact slope_code h

theorem same_level (hc : Rank.Projection.Clean P) (he : Wiring.Edge P t x y)
    (hp : p ∈ P) (h : level (tilt P t) x = level (tilt P t) p) :
    Collinear ℝ ({x,y,p} : Set ℂ) := by
  by_cases hxp : x=p
  · subst p
    simpa [Set.insert_comm x y] using collinear_pair ℝ y x
  have h₁ := hc.re_ne he.fst hp hxp
  have h₂ := hc.re_ne he.fst he.snd he.ne
  rw [collinear_iff_code he.ne hxp,←visible_code h₁,←visible_code h₂]
  exact congrArg wrap (he.tilt_eq.symm.trans ((chord_level h₁).mpr h).symm)

theorem through_tick (hc : Rank.Projection.Clean P) (h : U ⊆ P)
    (hu : Collinear ℝ (U : Set ℂ))
    (hx : x ∈ U) (hy : y ∈ U) (hn : x ≠ y)
    (hp : p ∈ U) (hw : w ∈ U) (hne : p ≠ w) :
    tick P p w = tick P x y := by
  have h' : Rank.Projection.Clean U := ⟨fun _ ha _ hb => hc.sep (h ha) (h hb)⟩
  have hs := level_line h' hu hx hy hn
  have hg := (chord_level (hc.re_ne (h hp) (h hw) hne)).mpr
    ((hs p hp).trans (hs w hw).symm)
  rw [tick,tick,hg]

theorem rank_ball (hc : Rank.Projection.Clean P)
    (h : U ⊆ P) (hr : ∀ u ∈ U, |place P t u-r| ≤ (↑N:ℤ)) :
    U.card ≤ 2*N+1 := by
  have hh : U.card ≤ (Tail.axis N).card := by
    apply card_le_card_of_injOn (fun u => place P t u-r)
    · exact fun u hu => mem_Icc.mpr (abs_le.mp (hr u hu))
    exact fun _ hx _ hy he => SpanCount.order_inj hc t (h hx) (h hy) (sub_left_inj.mp he)
  rwa [Tail.size_axis] at hh

theorem short_strip (hc : Rank.Projection.Clean P) (he : Angles.Short P K e)
    (hp : p ∈ P) (ht : time P e=t) {W : ℝ} (hg : W < |gap P t e.1 p|)
    (hr : |place P t p-place P t e.1| ≤ (↑N:ℤ)) :
    ∃ up : Bool, (strip P t e.1 W up).card ≤ 2*N+1+K := by
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp he.1
  have h₀ : Wiring.Edge P t e.1 e.2 := ⟨hx,hy,hn,ht⟩
  let up := decide (0 ≤ gap P t e.1 p)
  let Y := P.filter fun u => |place P t u - place P t e.1| ≤ (↑N:ℤ)
  let Z := P.filter fun u => Collinear ℝ ({e.1,e.2,u} : Set ℂ)
  have hY : Y.card ≤ 2*N+1 :=
    rank_ball hc (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have hZ : Z.card ≤ K := he.2.le
  refine ⟨up,le_trans (card_le_card (t:=Y ∪ Z) ?_) ((card_union_le ..).trans
    (Nat.add_le_add hY hZ))⟩
  intro u hu
  obtain ⟨hu,hs⟩ := mem_filter.mp hu
  by_cases hh : gap P t e.1 u=0
  · exact mem_union_right _ (mem_filter.mpr ⟨hu,same_level hc h₀ hu (sub_eq_zero.mp hh).symm⟩)
  refine mem_union_left _ (mem_filter.mpr ⟨hu,?_⟩)
  change (if up then 0 ≤ gap P t e.1 u ∧ gap P t e.1 u ≤ W
    else 0 ≤ -gap P t e.1 u ∧ -gap P t e.1 u ≤ W) at hs
  have h₁ := abs_le.mp hr
  rcases le_total 0 (gap P t e.1 p) with h|h
  · rw [abs_of_nonneg h] at hg
    rw [ite_eq_left (by simp [up,h])] at hs
    have ha := before_level hc hx hu h₀ (sub_pos.mp (lt_of_le_of_ne hs.1 (Ne.symm hh)))
    have hb := before_level hc hu hp h₀ (sub_lt_sub_iff_right _ |>.mp (hs.2.trans_lt hg))
    exact abs_le.mpr ⟨by omega,by omega⟩
  rw [abs_of_nonpos h] at hg
  by_cases hv : 0 ≤ gap P t e.1 p
  · rw [ite_eq_left (by simp [up,hv])] at hs
    linarith [hs.1,hs.2]
  rw [ite_eq_right (by simp [up,hv])] at hs
  have ha := before_level hc hu hx h₀
    (sub_neg.mp (lt_of_le_of_ne (neg_nonneg.mp hs.1) hh))
  have hb := before_level hc hp hu h₀ (sub_lt_sub_iff_right _ |>.mp (neg_lt_neg_iff.mp (hs.2.trans_lt hg)))
  exact abs_le.mpr ⟨by omega,by omega⟩

end Directions.BandGap.Lift.TwoObserver
