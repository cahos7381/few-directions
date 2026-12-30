/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildObservers

/-!
# Same-velocity pairs produce angular witnesses unless their actual column is near
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
variable {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {z u : ℤ → ℝ} {g : ℕ → ℝ} {i k l j a b : ℤ}


def apart (R t d : ℕ) := d+R ≤ t ∨ t+R ≤ d

theorem RealRead.witness (h : RealRead x S w z u g)
    (he : (system B).speed x i = (system B).speed x k)
    (hi : i ≠ k) (hs : (system B).Swap x a i l) :
    ∀ᶠ n in atTop, ∀ R : ℕ, Angles.Doubles (S n).points (bead S w n i) (bead S w n k) →
      apart R (col S w n a) (cut S w n i k) →
      (bead S w n i,bead S w n l) ∈ Angles.witnesses (S n).points n R := by
  have hd := h.model.regular.typical.moves
  have hl := h.model.regular.typical.separates _ _ _ hs
  have ho {T : Set ℤ} (ht : T.Finite) := h.model.regular.observer h.model.many i l ht
  obtain ⟨p,hp,hp',hp''⟩ := ho (Set.finite_singleton a)
  obtain ⟨q,hq,hq',hq''⟩ := ho ((Set.finite_singleton a).insert ((system B).contact x p l))
  have hp₀ : (system B).contact x p l ≠ a := hp''
  have hq₀ : (system B).contact x q l ≠ a := fun h => hq'' (.inr h)
  have hne : (system B).contact x q l ≠ (system B).contact x p l := fun h => hq'' (.inl h)
  have ht := h.data
  have h₁ := (system B).swap_symm (hd.contacts hp'.symm)
  have h₂ := (system B).swap_symm (hd.contacts hq'.symm)
  filter_upwards [ht.mem i,ht.mem l,ht.mem k,ht.ne hs.ne,ht.ne hi,ht.cut_eq hs,h.bracket he hl a,
    h.observer he hp hp' hp₀,h.observer he hq hq' hq₀,ht.cut_eq h₁,ht.away h₂ hne]
    with n hmi hml hmk hnil hnik hc hb h₃ h₄ h₅ h₆ R hy hR
  apply mem_filter.mpr
  refine ⟨mem_offDiag.mpr ⟨hmi,hml,hnil⟩,?_⟩
  unfold Angles.Witness
  dsimp only
  unfold cut at hc h₅ h₆
  rw [hc]
  exact ⟨_,hmk,hnik,hy,hR,hb,_,_,h₃,h₄,by rw [h₅]; exact h₆.symm⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
