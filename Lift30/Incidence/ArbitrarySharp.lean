/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryPrice
public import Lift30.Incidence.ArbitraryTwentyFive

/-!
# Sharp parity-dependent direction thresholds for point sets in arbitrary position
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound

variable {P A : Finset ℂ} {B : ℕ} {f : ℂ → Prop}

namespace Wheel

theorem shape_of_orbit (g : Principal P A f 2) (hn : 9000000*2^7 ≤ P.card)
    (hm : (codes P).card ≤ 2*P.card) (hu : 1 ≤ (((P \ A).erase 0).image symmetry).card) :
    ∃ (G : PlaneMap) (h : ℕ) (p : ℂ), Shape (P.image G) (A.image G) h p := by
  have hq := g.count
  obtain ⟨G,h,hh,hl,hg,ht⟩ := OrbitGap.polygon g (D := 1) le_rfl hn hm (by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 <
    ((((P.image G) \ (A.image G)).erase 0).image symmetry).card by omega)
  obtain ⟨p,hp,_⟩ := mem_image.mp hz
  refine ⟨G,h,p,hg,hh,hl,hp,?_⟩
  intro hs
  have he := hg.bound
  have hc := card_image_of_injective P G.injective
  have hb : Layered (P.image G) (A.image G) 2 h :=
    ⟨hg,hh,hl,hs,by omega,le_rfl,by rwa [card_codes_affine,hc]⟩
  exact hb.even

theorem principal_disc (g : Principal P A f 2) (e : Ceiling) (hb : LineBound P B)
    (hn : 9000000*2^7 ≤ P.card)
    (hm : (lines P).card + threshold B P.card ≤ 2*P.card) :
    ∀ x ∈ P, x = 0 ∨ ‖x‖ = 1 := by
  by_cases h : (((P \ A).erase 0).image symmetry).card < 1
  · have g' : Principal P A f 1 := ⟨g.standard,g.sub,g.onCurve,g.offCurve,h⟩
    exact OrbitGap.disc g' (by have := threshold_low B P.card;omega)
  obtain ⟨G,h,p,hp⟩ := shape_of_orbit g hn (by rw [←card_lines];omega) (by omega)
  have hc := hp.price e (hb.image_affine G)
  rw [card_codes_affine,←card_lines,card_image_of_injective _ G.injective] at hc
  exact (hm.not_gt hc).elim

end Wheel

/-- Conditional on a large conic, a constant gap depending only on parity
and the maximum number of collinear points forces an ellipse with its centre
allowed. There is no general position condition. -/
theorem ArbitraryChief.sharp (ha : ArbitraryChief P 2) (e : Wheel.Ceiling)
    (hb : LineBound P B) (hn : 9000000*2^7 ≤ P.card)
    (hm : (lines P).card + Wheel.threshold B P.card ≤ 2*P.card) :
    EllipseOrCentre P := by
  obtain ⟨X,hX,hg,he,hc,_⟩ := ha
  obtain ⟨F,f,A,_,g⟩ := principal_of_two_thirds hg hX he (D := 2) le_rfl
    (by omega) hn (by omega)
  have ht := Wheel.principal_disc g e (hb.image_affine F)
    (by rwa [card_image_of_injective _ F.injective])
    (by rwa [card_lines_affine,card_image_of_injective _ F.injective])
  exact ⟨F,fun x hx => ht _ (mem_image_of_mem _ hx)⟩

theorem ArbitraryChief.parity (ha : ArbitraryChief P 2) (e : Wheel.Ceiling)
    (hn : 9000000*2^7 ≤ P.card) (hm : (lines P).card + 19 + 2*(P.card%2) ≤ 2*P.card) :
    EllipseOrCentre P := by
  have hb : LineBound P P.card := fun _ hs _ => card_le_card hs
  exact ha.sharp e hb hn (by have := Wheel.threshold_high P.card P.card;omega)

theorem ArbitraryChief.twenty_one (ha : ArbitraryChief P 2) (e : Wheel.Ceiling)
    (hn : 9000000*2^7 ≤ P.card) (hm : (lines P).card+21 ≤ 2*P.card) :
    EllipseOrCentre P :=
  ha.parity e hn (by omega)

end Directions.BandGap.Lift

