/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryAxisCap

/-!
# Complete classification at the first exceptional direction count
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound

open scoped ComplexConjugate

variable {P A : Finset ℂ} {B h : ℕ} {p : ℂ}

namespace Wheel

/-- In the first case the axis goes through opposite vertices. In the
second case it bisects opposite edges. The latter case requires an odd
multiple of thirty, and only the secondary radii occur. -/
def Marked (P : Finset ℂ) (B h : ℕ) (p : ℂ) : Prop :=
  if 4+P.card%2 ≤ B then
    ∃ u ∈ roots h, ∃ r : ℂ, p = u*r ∧ conj r = r ∧
      (30 ∣ h ∧ Fu.Golden r ∨ 60 ∣ h ∧ Fu.Secondary r) ∧
      (B = 4 → ∃ x ∈ axisFive p u, x ∉ P)
  else
    ∃ u r : ℂ, p = u*r ∧ conj r = r ∧ ‖u‖ = 1 ∧ u^h = -1 ∧
      (∃ k : ℕ, h = 30*k ∧ Odd k) ∧ Fu.Secondary r

/-- The complete wheel in odd cardinalities, or a wheel with one point
deleted in even cardinalities, with the indicated radius and axial condition. -/
def Canonical (P : Finset ℂ) (B : ℕ) : Prop :=
  ∃ h p, Near P h p ∧ Marked P B h p

namespace Near
variable (v : Near P h p)
include v

theorem axis_eq {u r : ℂ} (hu : u ∈ roots h) (he : p = u*r) (hr : conj r = r) :
    u^2 = code p := by
  have hn : r ≠ 0 := right_ne_zero_of_mul (he.symm.trans_ne v.nz)
  rw [he,code_mul,code_unit (v.unit _ hu),code,hr,div_self hn,mul_one]

theorem marked (hb : LineBound P B) (he : Edge P B) : Marked P B h p := by
  have hc := v.edge_iff.mp he
  unfold Marked
  split
  · rename_i hl
    rw [ite_eq_left hl] at hc
    obtain ⟨u,hu,r,hp,hr,hg⟩ := Fu.ends_fourteen v.pos v.nz v.off hc
    exact ⟨u,hu,r,hp,hr,hg,fun e => (v.axis_four hu (v.axis_eq hu hp hr)).mp (e ▸ hb)⟩
  rename_i hl
  rw [ite_eq_right hl] at hc
  obtain ⟨u,r,hp,g⟩ := v.shifted hb hl
  rw [hp] at hc
  obtain ⟨m,hm,ho,⟨k,hk⟩,hr⟩ := g.twelve_iff.mp hc
  exact ⟨u,r,hp,g.real,g.unit,g.power,⟨k,by omega,by rw [Nat.odd_iff] at *;omega⟩,hr⟩

theorem of_marked (hm : Marked P B h p) : Edge P B ∧ (3 ≤ B → LineBound P B) := by
  rw [v.edge_iff]
  unfold Marked at hm
  split_ifs at hm ⊢
  · rename_i hl
    obtain ⟨u,hu,r,hp,hr,hg,ha⟩ := hm
    refine ⟨(Fu.ends_iff v.pos v.nz v.off).mpr ⟨u,hu,r,hp,hr,hg⟩,fun _ => ?_⟩
    by_cases hb : B = 4
    · rw [hb]
      exact (v.axis_four hu (v.axis_eq hu hp hr)).mpr (ha hb)
    exact (v.five.mono v.sub).weaken (by omega)
  obtain ⟨u,r,hp,hr,hu,he,⟨k,hk,ho⟩,hs⟩ := hm
  have hn : r ≠ 0 := right_ne_zero_of_mul (hp.symm.trans_ne v.nz)
  have hr' : ‖r‖ ≠ 1 := by
    have := v.off
    rwa [hp,norm_mul,hu,one_mul] at this
  have g : Shift.Row h u r := ⟨v.pos,v.even,hu,he,hr,hn,hr'⟩
  constructor
  · rw [hp]
    exact g.twelve_iff.mpr ⟨15*k,by omega,by rw [Nat.odd_iff] at *;omega,dvd_mul_right _ k,hs⟩
  intro hb
  have hne : (code p)^(15*k) ≠ 1 := by
    rw [hp,g.axis,←pow_mul,show 2*(15*k)=h by omega,he]
    norm_num
  exact ((v.three (by omega) hne).mono v.sub).weaken hb

end Near

theorem Canonical.extreme (hc : Canonical P B) :
    ¬EllipseOrCentre P ∧ (lines P).card + threshold B P.card = 2*P.card+1 ∧
    (3 ≤ B → LineBound P B) := by
  obtain ⟨h,p,v,hm⟩ := hc
  rw [card_lines]
  exact ⟨v.nonellipse,v.of_marked hm⟩

theorem Canonical.pullback {F : PlaneMap} (hc : Canonical (P.image F) B) :
    ¬EllipseOrCentre P ∧ (lines P).card + threshold B P.card = 2*P.card+1 ∧
    (3 ≤ B → LineBound P B) := by
  obtain ⟨he,hm,hb⟩ := hc.extreme
  rw [card_lines_affine,card_image_of_injective _ F.injective] at hm
  refine ⟨?_,hm,fun h => by simpa using (hb h).image_affine F.symm⟩
  rintro ⟨T,hT⟩
  apply he
  refine ⟨F.symm.trans T,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  simpa using hT x hx

theorem Canonical.sizes (hc : Canonical P B) :
    ∃ k : ℕ, P.card = 30*k+2+P.card%2 ∧ (B < 4+P.card%2 → Odd k) := by
  obtain ⟨h,p,v,hm⟩ := hc
  have := v.size_eq
  unfold Marked at hm
  split at hm
  · obtain ⟨u,hu,r,hp,hr,⟨⟨k,hk⟩,_⟩|⟨⟨k,hk⟩,_⟩,_⟩ := hm
    · exact ⟨k,by omega,by omega⟩
    exact ⟨2*k,by omega,by omega⟩
  obtain ⟨u,r,hp,hr,hu,he,⟨k,hk,ho⟩,hs⟩ := hm
  exact ⟨k,by omega,fun _ => ho⟩

end Wheel

/-- For a set with a large conic, all first exceptions are affine images
of the marked wheels above. This version assumes the prescribed line bound. -/
theorem ArbitraryChief.edge_iff (ha : ArbitraryChief P 2) (hb : LineBound P B)
    (hn : 9000000*2^7 ≤ P.card) :
    (¬EllipseOrCentre P ∧ (lines P).card + Wheel.threshold B P.card = 2*P.card+1) ↔
      ∃ F : PlaneMap, Wheel.Canonical (P.image F) B := by
  constructor
  · rintro ⟨he,hm⟩
    have := Wheel.threshold_low B P.card
    obtain ⟨X,hX,hg,he',hc,_⟩ := ha
    obtain ⟨F,f,A,_,g⟩ := principal_of_two_thirds hg hX he' (D:=2) le_rfl
      (by omega) hn (by omega)
    have hF := card_image_of_injective P F.injective
    by_cases h : ((((P.image F) \ A).erase 0).image symmetry).card < 1
    · have g' : Principal (P.image F) A f 1 := ⟨g.standard,g.sub,g.onCurve,g.offCurve,h⟩
      have hl := OrbitGap.disc g' (by rw [card_lines_affine,hF];omega)
      exact (he ⟨F,fun x hx => hl _ (mem_image_of_mem _ hx)⟩).elim
    obtain ⟨G,h,p,hp⟩ := Wheel.shape_of_orbit g (by omega)
      (by rw [card_codes_affine,←card_lines,hF];omega) (by omega)
    have he : Wheel.Edge ((P.image F).image G) B := by
      rwa [Wheel.Edge,card_codes_affine,card_codes_affine,←card_lines,
        card_image_of_injective _ G.injective,hF]
    have hb' := (hb.image_affine F).image_affine G
    have v := hp.near hb' he (by rw [card_image_of_injective _ G.injective,hF];omega)
    refine ⟨F.trans G,?_⟩
    have hv : Wheel.Canonical ((P.image F).image G) B := ⟨h,p,v,v.marked hb' he⟩
    rw [image_image] at hv
    exact hv
  rintro ⟨F,hc⟩
  exact ⟨hc.pullback.1,hc.pullback.2.1⟩

/-- The line bound as well as the direction count is characterized by the model. -/
theorem ArbitraryChief.marked_iff (ha : ArbitraryChief P 2) (hB : 3 ≤ B)
    (hn : 9000000*2^7 ≤ P.card) :
    (LineBound P B ∧ ¬EllipseOrCentre P ∧
      (lines P).card + Wheel.threshold B P.card = 2*P.card+1) ↔
      ∃ F : PlaneMap, Wheel.Canonical (P.image F) B := by
  refine ⟨fun h => (ha.edge_iff h.1 hn).mp h.2,?_⟩
  rintro ⟨F,hc⟩
  exact ⟨hc.pullback.2.2 hB,hc.pullback.1,hc.pullback.2.1⟩

end Directions.BandGap.Lift

