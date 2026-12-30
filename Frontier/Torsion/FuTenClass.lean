/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenPairs
public import Frontier.Torsion.FuTenTwentyOne

/-!
# Complete classification in the presence of one full sign cell
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six
namespace Ten

variable {m h : ℕ} {p k s t : ℂ} {F : Form}

/-- The two finite families, allowing source and target rotations,
target inversion and a choice of primitive generator. -/
def Models (h : ℕ) (F : Form) : Prop :=
  (30∣h ∧ ∃ z : ℂ, IsPrimitiveRoot z 30 ∧ Nonempty (Relation h F (chord (apex z)))) ∨
  (42∣h ∧ ∃ u : ℂ, IsPrimitiveRoot u 21 ∧ Nonempty (Relation h F (pole (u^7) u)))

theorem Radius.relate (d : Radius m p k) :
    ∃ z : ℂ, IsPrimitiveRoot z 30 ∧ Nonempty (Relation (2*m) (chord p) (chord (apex z))) := by
  obtain ⟨z,hz,he⟩ := d.model
  refine ⟨z,hz,?_⟩
  rcases he with rfl|rfl
  · exact ⟨identity ..⟩
  have hn : (-1 : ℂ)^(2*m)=1 := by rw [pow_mul,neg_sq,one_pow,one_pow]
  refine ⟨-1,-1,false,hn,hn,?_⟩
  intro x y _ _
  change (chord (-(apex z))).Holds x y ↔ (chord (apex z)).Holds (-1*x) (-1*y)
  rw [chord,chord,ray_iff,ray_iff,map_neg]
  constructor <;> intro h <;> linear_combination -h

theorem four_model (hm : Odd m) (hf : F.Proper) (hg : F.Mixed) (ha : AxisFree F)
    (hc : 8<(dom F (2*m)).card) (hs : Sign s) (ht : Sign t)
    (hp : (squareCell m F s t).card=4) : Models (2*m) F := by
  obtain ⟨p,q,⟨r⟩⟩ := ready_of_four hm hf hg hs ht hp
  have he := ha.transport r q.twice
  rw [r.card q.twice] at hc
  by_cases h : (squareCell m (chord p) (-1) 1).card=2
  · obtain ⟨hd,_,u,hu,⟨g⟩⟩ := six_class hm q.proper q.mixed he hc (Or.inl rfl : Sign 1)
      (Or.inl rfl) q.card h
    exact Or.inr ⟨hd,u,hu,⟨r.trans g q.twice⟩⟩
  obtain ⟨k,hk⟩ := q.radius he hc h
  obtain ⟨z,hz,⟨g⟩⟩ := hk.relate
  rw [g.card q.twice] at hc
  exact Or.inl ⟨thirty_dvd hz q.twice hc,z,hz,⟨r.trans g q.twice⟩⟩

theorem Models.exact (d : Models h F) (hh : 0<h) (hf : F.Proper) (hg : F.Mixed) :
    AxisFree F ∧ (dom F h).card=10 ∧ (torsion F).ncard=10 := by
  suffices ∃ G : Form,Nonempty (Relation h F G) ∧ AxisFree G ∧ 10≤(dom G h).card by
    obtain ⟨G,⟨g⟩,ha,hb⟩ := this
    have hu := ha.transport (g.symm hh) hh
    rw [←g.card hh] at hb
    have hs := Set.ncard_le_ncard (dom_subset F hh) (torsion_finite hf hg)
    rw [Set.ncard_coe_finset] at hs
    have hv := hu.bound hf hg
    exact ⟨hu,by omega,by omega⟩
  rcases d with ⟨hd,z,hz,g⟩|⟨hd,z,hz,g⟩
  · obtain ⟨ha,hb,_⟩ := thirty hz
    exact ⟨_,g,ha,hb.ge.trans (card_le_card (domain_lift _ (by decide) hh hd))⟩
  obtain ⟨ha,hb,_⟩ := twenty_one hz
  exact ⟨_,g,ha,hb.ge.trans (card_le_card (domain_lift _ (by decide) hh hd))⟩

theorem four_class (hm : Odd m) (hf : F.Proper) (hg : F.Mixed) (ha : AxisFree F)
    (hc : 8<(dom F (2*m)).card) (hs : Sign s) (ht : Sign t)
    (hp : (squareCell m F s t).card=4) :
    (dom F (2*m)).card=10 ∧ (torsion F).ncard=10 ∧ Models (2*m) F := by
  have d := four_model hm hf hg ha hc hs ht hp
  have he := d.exact (Nat.mul_pos (by decide) (positive hm)) hf hg
  exact ⟨he.2.1,he.2.2,d⟩

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
