/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatScale

/-!
# Uniform localization on every sufficiently large board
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

open Rank.Wild.Drawing

structure SelectionAt (P : Finset ℂ) (E F G : Finset (ℂ × ℂ)) (K d C W : ℕ) : Prop where
  chosen : Oriented E F
  dense : Dense P d G
  geometry : ∃ h : Geometry P F K, h.Refit C W G

theorem SelectionAt.block (s : SelectionAt P E F G K d C W) :
    Block P (lhs F) (rhs F) E G K := by
  obtain ⟨h,hh⟩ := s.geometry
  exact h.narrow.block hh.sub (s.chosen.mono hh.sub)

theorem SelectionAt.atlas (s : SelectionAt P E F G K d C W) :
    HasAtlas P E (C^2+d+1) := by
  obtain ⟨h,hh⟩ := s.geometry
  exact h.hasAtlas s.chosen s.dense hh (by omega) (by omega) (by omega)

section Sequences

variable {P : ℕ → Finset ℂ} {B : ℝ}

theorem select_uniform (hb : Rank.Wild.Drawing.Boards P B) (hl : SlowLines P D)
    (ht : ThinTraces P) (q : ℕ) :
    ∃ K d C, 0 < K ∧ 0 < d ∧ ∀ᶠ n in atTop, ∀ E ⊆ (P n).offDiag,
      (P n).card^2 ≤ q*E.card →
      ∃ F G, SelectionAt (P n) E F G K d C (rootBound 3 (P n).card) := by
  let j := q+1
  let K := 2304*(4*j)
  let d := geometryPrice D K (2*j)+1
  let C := Geometry.ratio D K (4*d)
  let a := 2*(2*(2*(2*d)))
  have hj : 0 < j := Nat.succ_pos _
  have hk : 0 < K := by unfold K;positivity
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨L,R,hr⟩ := hl.remote ht hb
  refine ⟨K,a,C,hk,by unfold a;positivity,?_⟩
  filter_upwards [short_eventually hb hl (show 0 < 4*j by positivity),
    ready_eventually hb hl hr hk (4*(2*(2*d))),
    hb.size.eventually (eventually_ge_atTop (geometryStart K (2*j))),
    hb.size.eventually (eventually_gt_atTop (reachStart C K (4*(2*(2*(2*d))))^4))]
    with n hs hr₀ hg hw E he he'
  have hE : Dense (P n) j E := he'.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  obtain ⟨U,hu,hU,hu'⟩ := dense_trim hE _ (hs _ he)
  obtain ⟨F,hf,hF,⟨h⟩⟩ := prepare (hb.regular n) hu' hU hg (by positivity) hk (hl.count n)
  have hd' : Dense (P n) d F := hF.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  obtain ⟨hw₁,hw₂⟩ := fourth_root hw
  obtain ⟨G,hG,hh⟩ := h.refit hd' hr₀ hw₁ hw₂
  exact ⟨F,G,hf.widen hu,hG,h,hh⟩

/-- Every positive-density family has an atlas with fixed constants. -/
theorem localization (hb : Rank.Wild.Drawing.Boards P B) (hl : SlowLines P D)
    (ht : ThinTraces P) : Localization P := by
  intro q
  obtain ⟨K,d,C,_,_,hh⟩ := select_uniform hb hl ht q
  refine ⟨C^2+d+1,?_⟩
  filter_upwards [hh] with n hn E he he'
  obtain ⟨F,G,hs⟩ := hn E he he'
  exact hs.atlas

end Sequences

end Directions.BandGap.Lift.TwoObserver.Selection
