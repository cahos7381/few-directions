/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryOrbit
public import Directions.Occupancy.NearTwo

/-!
# A gap of twenty-five forces an ellipse with its centre allowed
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound

variable {P A : Finset ℂ} {D : ℕ} {f : ℂ → Prop}

/-- The same gap improves the number of exceptional points from 2D+1 to
2D−1, and lowers the cutoff in the uniqueness conclusion by two. -/
theorem ArbitraryChief.gap (ha : ArbitraryChief P (D+1)) (hd : 1 ≤ D)
    (hn : 9000000*(D+1)^7 ≤ P.card)
    (hm : (lines P).card+30*D^2+1 < (D+1)*P.card+7*D) :
    ArbitraryChief P D := by
  obtain ⟨F,f,B,h⟩ := ha.principal_gap hd hn hm
  refine ⟨B.image F.symm,?_,h.gen.image_affine F.symm,h.conic.image_affine F.symm,?_,?_⟩
  · have := image_mono F.symm h.sub
    rwa [image_affine_symm] at this
  · have hb := h.bound
    rw [card_image_of_injective _ F.injective] at hb
    rw [card_image_of_injective _ F.symm.injective]
    omega
  intro U hu hU hc
  have := image_mono F.symm (h.dominates (image_mono F hu) (hU.image_affine F)
    (by rwa [card_image_of_injective _ F.injective]))
  rwa [image_affine_symm] at this

theorem OrbitGap.disc (g : Principal P A f 1)
    (hm : (lines P).card+7 ≤ 2*P.card) : ∀ x ∈ P, x = 0 ∨ ‖x‖ = 1 := by
  have hb : P.card ≤ A.card+1 := by simpa using g.bound
  have hc : (codes A).card + 7 ≤ 2*P.card := by
    rw [card_lines] at hm
    have := card_le_card (codes_mono g.sub)
    omega
  rcases g.standard with rfl|rfl|rfl
  · intro x hx
    by_cases ha : x ∈ A
    · exact Or.inr (g.onCurve _ ha)
    by_contra! h
    have hz : x ∈ (P \ A).erase 0 := mem_erase.mpr ⟨h.1,mem_sdiff.mpr ⟨hx,ha⟩⟩
    have hp := card_pos.mpr (show (((P \ A).erase 0).image symmetry).Nonempty from
      ⟨_, mem_image_of_mem _ hz⟩)
    have := g.count
    omega
  · have := para_lower g.onCurve
    omega
  have := hyper_lower g.onCurve
  omega

theorem ArbitraryChief.twenty_five (ha : ArbitraryChief P 2)
    (hn : 9000000*2^7 ≤ P.card) (hm : (lines P).card+25 ≤ 2*P.card) :
    EllipseOrCentre P := by
  obtain ⟨F,f,B,g⟩ := ha.principal_gap (D := 1) le_rfl hn (by omega)
  have ht := OrbitGap.disc g (by
    rw [card_lines_affine,card_image_of_injective _ F.injective]
    omega)
  exact ⟨F,fun x hx => ht _ (mem_image_of_mem _ hx)⟩

end Directions.BandGap.Lift

