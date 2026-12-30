/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ElekesLinear
public import Lift30.Background.Structure.StableUnion

/-!
# An absolute gap excludes a full collection of noncentral exceptional pairs
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound

variable {P A : Finset ℂ} {D h : ℕ} {f : ℂ → Prop}

namespace OrbitGap

/-- Rotation preserves the number of occupied nonzero orbits, including
those for which only one member of the pair belongs to the set. -/
theorem turn_count (P A : Finset ℂ) (c : ℂ) (hc : c ≠ 0) :
    (((P.image (multiplyBy c hc) \ A.image (multiplyBy c hc)).erase 0).image symmetry).card =
      (((P \ A).erase 0).image symmetry).card := by
  let G := multiplyBy c hc
  have h₀ : G 0 = 0 := by simp [G]
  have he : (((P.image G \ A.image G).erase 0).image symmetry) =
      (((P \ A).erase 0).image symmetry).image (c^2 * ·) := by
    rw [←image_sdiff _ _ G.injective,←h₀,←image_erase G.injective,image_image,image_image]
    simp only [G,Function.comp_def,multiplyBy_apply,symmetry,mul_pow,mul_zero]
  exact (congrArg Finset.card he).trans (card_image_of_injective _
    (fun _ _ h => mul_left_cancel₀ (pow_ne_zero 2 hc) h))

/-- The full number of distinct orbits forces the core onto a single regular
polygon. The number of actual exceptional points may be much smaller than 2D. -/
theorem polygon (g : Principal P A f (D+1)) (hd : 1 ≤ D)
    (hn : 9000000*(D+1)^7 ≤ P.card) (hm : (codes P).card ≤ (D+1)*P.card)
    (hf : (((P \ A).erase 0).image symmetry).card = D) :
    ∃ (G : PlaneMap) (h : ℕ), 0 < h ∧ OneLayer (A.image G) h ∧
      Principal (P.image G) (A.image G) (fun z => ‖z‖ = 1) (D+1) ∧
      ((((P.image G) \ (A.image G)).erase 0).image symmetry).card = D := by
  obtain ⟨ha,hb,rfl⟩ := g.chord_budget (by omega) hn hm (by omega)
  have h₀ := Nat.one_le_pow 7 (D+1) (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have hu : ‖x⁻¹‖ = 1 := by rw [norm_inv,g.onCurve x hx,inv_one]
  let G := multiplyBy x⁻¹ (unit_ne hu)
  have hg : Principal (P.image G) (A.image G) (fun z => ‖z‖ = 1) (D+1) := g.turn hu
  have h₁ : 1 ∈ A.image G :=
    mem_image.mpr ⟨x,hx,inv_mul_cancel₀ (unit_ne (g.onCurve _ hx))⟩
  have ha' := card_image_of_injective A G.injective
  have hb' : 2*(codes (A.image G)).card < 3*(A.image G).card := by
    rwa [card_codes_affine,ha']
  obtain ⟨h,hh,hl|⟨t,ht⟩⟩ := circle_structure hg.onCurve h₁
    (by unfold productThreshold;omega) (by omega)
  · exact ⟨G,h,hh,hl,hg,(turn_count P A _ _).trans hf⟩
  have := ht.size hh (unit_ne (hg.onCurve _ ht.mem))
  rw [ht.card] at hb'
  omega

/-- Counting one representative per orbit, even for incomplete pairs. -/
theorem polygon_count (g : Principal P A (fun z => ‖z‖ = 1) (D+1))
    (hh : 0 < h) (ha : OneLayer A h)
    (hf : (((P \ A).erase 0).image symmetry).card = D) :
    h + D*A.card + 10*D ≤ (codes P).card + 28*D^2 := by
  obtain ⟨I,hi,hu,hc⟩ := representatives _ hf.ge
  have hp (p) (hp : p ∈ I) : p ∈ P ∧ p ≠ 0 ∧ ‖p‖ ≠ 1 := by
    obtain ⟨hne,hp'⟩ := mem_erase.mp (hi hp)
    exact ⟨(mem_sdiff.mp hp').1,hne,g.offCurve _ hp'⟩
  have hv := outside_budget (codes A) I (fun _ => A) hh ha.dirs.subset
    (fun _ _ => ha.sub) (fun p h => (hp p h).2) hu
  have hs : codes A ∪ I.biUnion (fun p => outside h A p) ⊆ codes P := by
    refine union_subset (codes_mono g.sub) ?_
    intro d hd
    obtain ⟨p,hp',hd⟩ := mem_biUnion.mp hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_sdiff.mp hd).1
    exact code_sub_mem (g.sub hx) (hp _ hp').1
      (fun e => (mem_sdiff.mp (mem_erase.mp (hi hp')).2).2 (e ▸ hx))
  rw [ha.card hh,sum_const,smul_eq_mul,hc] at hv
  exact hv.trans (Nat.add_le_add_right (card_le_card hs) _)

theorem lower (g : Principal P A f (D+1)) (hd : 1 ≤ D)
    (hn : 9000000*(D+1)^7 ≤ P.card) (hm : (codes P).card ≤ (D+1)*P.card)
    (hf : (((P \ A).erase 0).image symmetry).card = D) :
    (D+1)*P.card + 7*D ≤ (codes P).card + 30*D^2 + 1 := by
  obtain ⟨G,h,hh,ha,hg,ht⟩ := polygon g hd hn hm hf
  have hl := polygon_count hg hh ha ht
  have hs := ha.size hh
  rw [card_codes_affine,card_image_of_injective _ G.injective] at hl
  rw [card_image_of_injective _ G.injective] at hs
  have he : P.card ≤ A.card + 2*D + 1 := by simpa using g.bound
  linarith only [hl,hs,Nat.mul_le_mul_left (D+1) he]

end OrbitGap

/-- An explicit constant gap below the next linear coefficient lowers the
number of nonzero exceptional orbits by one in arbitrary position. -/
theorem ArbitraryChief.principal_gap (ha : ArbitraryChief P (D+1)) (hd : 1 ≤ D)
    (hn : 9000000*(D+1)^7 ≤ P.card)
    (hm : (lines P).card+30*D^2+1 < (D+1)*P.card+7*D) :
    ∃ (F : PlaneMap) (f : ℂ → Prop) (A : Finset ℂ), Principal (P.image F) A f D := by
  obtain ⟨X,hX,hg,he,hs,_⟩ := ha
  have hd' : D+1 ≤ (D+1)^7 := Nat.le_self_pow (by decide) _
  have hD : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have hm' : (lines P).card ≤ (D+1)*P.card := by omega
  obtain ⟨F,f,A,_,g⟩ := principal_of_two_thirds hg hX he (by omega) (by omega) hn hm'
  refine ⟨F,f,A,g.standard,g.sub,g.onCurve,g.offCurve,?_⟩
  by_contra! h
  have hh := g.count
  have ht := OrbitGap.lower g hd (by rwa [card_image_of_injective _ F.injective])
    (by rwa [card_codes_affine,←card_lines,card_image_of_injective _ F.injective]) (by omega)
  rw [card_codes_affine,←card_lines,card_image_of_injective _ F.injective] at ht
  exact hm.not_ge ht

end Directions.BandGap.Lift

