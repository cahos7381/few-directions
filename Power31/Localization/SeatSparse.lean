/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatPass

/-!
# Uniform observation bounds on the retained family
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

namespace Geometry

variable (h : Geometry P F K)

theorem filter_cost (hh : h.Refit C W G) (hr : R ≤ W) (ha : 0 < A)
    (hc : 0 < c) (hk : 0 < k) (hl : (lines P).card ≤ D*P.card)
    (p : ℂ × ℂ → Prop) [DecidablePred p]
    (hb : 2*q*E.card ≤ P.card^2)
    (hf : ∀ e ∈ G, p e → ¬Fault P (lhs F) R A c k b (tariff D K (2*q) c k) e → e ∈ E) :
    q*(G.filter p).card ≤ P.card^2 := by
  let U := G.filter (Fault P (lhs F) R A c k b (tariff D K (2*q) c k))
  have hu : 2*q*U.card ≤ P.card^2 := h.faults hh hr ha hc hk hl (2*q) b
  have hs : G.filter p ⊆ U ∪ E := by
    intro e he
    obtain ⟨he,hp⟩ := mem_filter.mp he
    by_cases hz : Fault P (lhs F) R A c k b (tariff D K (2*q) c k) e
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hz⟩)
    exact mem_union_right _ (hf e he hp hz)
  apply (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le ..))).trans
  rw [mul_add]
  rw [mul_assoc] at hb hu
  omega

theorem line_cost (hh : h.Refit C W G) (hr : R ≤ W) (ha : 0 < A)
    (hc : 0 < c) (hk : 0 < k) (hl : (lines P).card ≤ D*P.card)
    (hb : 2*q*(P.offDiag.filter fun e => LineAt P e.1 e.2 k R (coefficient D K (2*q) c)).card
      ≤ P.card^2) :
    q*(G.filter (onLine P (lhs F) R A c k)).card ≤ P.card^2 := by
  apply h.filter_cost (b:=k^2) hh hr ha hc hk hl _ hb
  intro e he hp hf
  obtain ⟨u,hu,hm⟩ := hp
  exact mem_filter.mpr ⟨(h.narrow.short _ (hh.sub he)).1,
    line_test h.narrow.inputs hu hm (by_contra fun h' => hf ⟨u,hu,h'⟩)⟩

theorem ratio_cost {α₀ : ℝ} (hh : h.Refit C W G) (hr : R ≤ W) (ha : 0 < A)
    (hc : 0 < c) (hα : α₀ ≠ 0) (hl : (lines P).card ≤ D*P.card)
    (hb : 2*q*(P.offDiag.filter fun e => RatioAt P e.1 e.2 b R (scaled D K (2*q) c α₀) α₀).card
      ≤ P.card^2) :
    q*(G.filter (inRatio P (lhs F) R A c b α₀)).card ≤ P.card^2 := by
  apply h.filter_cost (b:=b) hh hr ha hc (show 0 < 1 by decide) hl _ hb
  intro e he hp hf
  obtain ⟨u,hu,hm⟩ := hp
  exact mem_filter.mpr ⟨(h.narrow.short _ (hh.sub he)).1,
    ratio_test h.narrow.inputs hα hu hm (by_contra fun h' => hf ⟨u,hu,h'⟩)⟩

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
