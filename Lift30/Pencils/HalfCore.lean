/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfLayers
public import Lift30.Incidence.ArbitraryOrbit
public import Lift30.Incidence.CapSharpGain

/-!
# At the next half-integer coefficient the core has at most two layers
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound

variable {D : ℕ} {P A : Finset ℂ} {f : ℂ → Prop}

namespace HalfFan

/-- Fewer than D nonzero antipodal classes occur. -/
def Fewer (P : Finset ℂ) (D : ℕ) : Prop :=
  ∃ (F : PlaneMap) (f : ℂ → Prop) (A : Finset ℂ), Principal (P.image F) A f D

theorem coarse (hd : 1 ≤ D) (hn : 9000000*(8*D)^7 ≤ P.card)
    (hm : 2*(codes P).card ≤ (2*D+3)*P.card) (g : Principal P A f (D+1))
    (he : (((P \ A).erase 0).image symmetry).card = D) :
    productThreshold ≤ A.card ∧ 50*(codes A).card ≤ 81*A.card ∧ f = (fun z => ‖z‖=1) := by
  have hs : P.card ≤ A.card+2*D+1 := by simpa using g.bound
  have ht := Nat.le_self_pow (by decide : (7:ℕ)≠0) (8*D)
  have hs' := Nat.pow_le_pow_right (show 0<8*D by omega) (by decide : 2 ≤ 7)
  have hx := Nat.one_le_pow 7 (8*D) (by omega)
  have ha : 6000000*(8*D)^7 ≤ A.card := by omega
  have hg : (codes P).card ≤ 8*D*P.card := by
    have hh := Nat.mul_le_mul_right P.card (show 2*D+3 ≤ 2*(8*D) by omega)
    linarith only [hm,hh]
  have hc := size_of_core g.gen g.sub (D:=8*D) (by omega) ha (by omega) hg
  obtain ⟨I,hi,hj,hI⟩ := representatives _ he.ge
  have hl := CapSharp.gain (g.standard.intersections hc g.onCurve g.offCurve) (by omega)
    g.gen g.sub (erase_subset ..) hi hj (by omega)
  rw [hI] at hl
  have h₀ : 15*(codes A).card+16*D*A.card ≤ 16*(codes P).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<D by omega)
    linarith only [hl]
  have h₁ : 50*(codes A).card ≤ 81*A.card := by
    have h₂ := Nat.mul_le_mul_left (2*D+3) hs
    linarith only [h₀,h₂,hm,ha,hs',ht,hx,Nat.zero_le D]
  refine ⟨by unfold productThreshold;omega,h₁,?_⟩
  rcases g.standard with h|h|h
  · exact h
  · subst f
    have := para_lower g.onCurve
    omega
  subst f
  have := hyper_lower g.onCurve
  omega

theorem layers (hd : 1 ≤ D) (hn : 9000000*(8*D)^7 ≤ P.card)
    (hm : 2*(codes P).card ≤ (2*D+3)*P.card) (g : Principal P A f (D+1))
    (he : (((P \ A).erase 0).image symmetry).card = D) :
    ∃ (G : PlaneMap) (h : ℕ), 0<h ∧ Circular (P.image G) (A.image G) D ∧
      (OneLayer (A.image G) h ∨ ∃ z, TwoLayers (A.image G) h z) := by
  obtain ⟨ha,hb,rfl⟩ := coarse hd hn hm g he
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by unfold productThreshold at ha;omega)
  have hu : ‖x⁻¹‖ = 1 := by rw [norm_inv,g.onCurve x hx,inv_one]
  let G := multiplyBy x⁻¹ (unit_ne hu)
  have hg : Principal (P.image G) (A.image G) (fun z => ‖z‖=1) (D+1) := g.turn hu
  have h₁ : 1 ∈ A.image G :=
    mem_image.mpr ⟨x,hx,inv_mul_cancel₀ (unit_ne (g.onCurve _ hx))⟩
  obtain ⟨h,hh,hl⟩ := circle_structure hg.onCurve h₁
    (by rwa [card_image_of_injective _ G.injective])
    (by rwa [card_codes_affine,card_image_of_injective _ G.injective])
  exact ⟨G,h,hh,⟨hg,(OrbitGap.turn_count P A _ _).trans he⟩,hl⟩

end HalfFan

open HalfFan in
theorem ArbitraryChief.half (ha : ArbitraryChief P (D+2)) (hd : 1 ≤ D)
    (hn : 9000000*(8*D)^7 ≤ P.card) (hm : 2*(lines P).card ≤ (2*D+3)*P.card) :
    Fewer P D ∨ ∃ (F : PlaneMap) (A : Finset ℂ) (h : ℕ), 0<h ∧ Circular (P.image F) A D ∧
      (OneLayer A h ∨ ∃ z, TwoLayers A h z) := by
  have h₀ := Nat.pow_le_pow_left (show D+1+1 ≤ 8*D by omega) 7
  have h₁ := Nat.pow_le_pow_right (show 0<8*D by omega) (by decide : 2 ≤ 7)
  have h₂ := Nat.pow_le_pow_left (show D+1 ≤ 8*D by omega) 2
  obtain ⟨F,f,A,g⟩ := ha.principal_gap (D:=D+1) (by omega) (by omega)
    (by linarith only [hn,h₁,h₂,hd,hm,Nat.zero_le P.card])
  by_cases h : ((((P.image F) \ A).erase 0).image symmetry).card < D
  · exact Or.inl ⟨F,f,A,g.standard,g.sub,g.onCurve,g.offCurve,h⟩
  have hc := g.count
  have hf := card_image_of_injective P F.injective
  obtain ⟨G,h,hh,c,hg⟩ := layers hd (by rwa [hf]) (by rwa [card_codes_affine,←card_lines,hf])
    g (by omega)
  rw [image_image] at c
  exact Or.inr ⟨F.trans G,_,h,hh,c,hg⟩

end Directions.BandGap.Lift

