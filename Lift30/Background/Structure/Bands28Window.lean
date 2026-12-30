module

public import Lift30.Background.Structure.Bands28Three
public import Directions.Conic.RimSpectrumCases
public import Lift30.Background.Structure.Tenth

/-!
# The three-layer window, including all choices of missing vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Wiring.Sectors Corners RimSpectrum

/-- k equal-step phases in circular coordinates, allowing omissions. -/
def RegularLayers (P : Finset ℂ) (h k : ℕ) : Prop :=
  ∃ (F : PlaneMap) (X : Finset ℂ), RunForm X k ∧ P.image F ⊆ Phase.lift h X

/-- A regular 2h-gon together with a rotated h-gon, allowing omissions. -/
def SplitLayers (P : Finset ℂ) (h : ℕ) : Prop :=
  ∃ (F : PlaneMap) (X : Finset ℂ), SplitForm X ∧ P.image F ⊆ Phase.lift h X

/-- The two original families, with the actual direction count. -/
def Old (P : Finset ℂ) : Prop :=
  ∃ h, (lines P).card=3*h ∧ (RegularLayers P h 2 ∨ Central P h)

/-- The two three-phase families. -/
def Triple (P : Finset ℂ) : Prop :=
  ∃ h, (lines P).card=5*h ∧ (RegularLayers P h 3 ∨ SplitLayers P h)

/-- All but at most two points on one conic. -/
def NearConic (P : Finset ℂ) : Prop :=
  ∃ S⊆P, OnConic S ∧ P.card≤S.card+2

theorem in_model (ho : Obstruction X) (hc : X.card=k)
    (hs : P.image F ⊆ Phase.lift h X) (hm : (2*k-1)*h+5≤2*P.card) :
    Model P h X := by
  have hh : h≠0 := by
    have hl := card_le_card hs
    rw [card_image_of_injective _ F.injective] at hl
    intro hz
    rw [hz] at hl
    have hz' : Phase.lift 0 X=∅ := by ext; simp [Phase.lift,Polynomial.nthRootsFinset_zero]
    rw [hz',card_empty] at hl
    omega
  have hu := card_le_card hs
  rw [card_image_of_injective _ F.injective,card_lift (Nat.pos_of_ne_zero hh) ho.unit,hc] at hu
  refine ⟨ho,F,ho.unit,hs,?_⟩
  rw [card_image_of_injective _ F.injective,card_lift (Nat.pos_of_ne_zero hh) ho.unit,hc]
  rw [Nat.sub_mul,one_mul,mul_assoc] at hm
  omega

theorem regular_model (hk : 2≤k) (hs : RegularLayers P h k)
    (hm : (2*k-1)*h+5≤2*P.card) : ∃ X, X.card=k ∧ Model P h X := by
  obtain ⟨F,X,hx,ht⟩ := hs
  obtain ⟨hc,ho⟩ := run_info hx hk
  exact ⟨X,hc,in_model ho hc ht hm⟩

theorem triple_model (hs : RegularLayers P h 3 ∨ SplitLayers P h)
    (hm : 5*h+5≤2*P.card) : ∃ X, X.card=3 ∧ Model P h X := by
  rcases hs with h|⟨F,X,hx,ht⟩
  · exact regular_model (by decide) h hm
  obtain ⟨hc,ho⟩ := split_info hx
  exact ⟨X,hc,in_model ho hc ht hm⟩

theorem actual_three (hs : RegularLayers P h 3 ∨ SplitLayers P h)
    (hm : 5*h+5≤2*P.card) (hn : 5≤P.card) :
    OnEllipse P ∧ (lines P).card=5*h ∧ P.card≤3*h ∧ ¬FitsOrder P (5*h) := by
  obtain ⟨X,hx,f⟩ := triple_model hs hm
  have hl := f.count
  have hu := f.size
  rw [hx] at hl hu
  refine ⟨f.ellipse,hl,hu,?_⟩
  exact (show (lines P).card=5*h from hl) ▸ f.fails hn

theorem conic (hg : General P) (hn : 2000≤P.card)
    (hm : 4*(lines P).card≤7*P.card) (hc : NearConic P) : EllipseOrCentre P := by
  obtain ⟨A,ha,he,hl⟩ := hc
  apply conic_rigid hg ha (by omega) he (by omega)
  have ht : P.card ≤ 5*(2*A.card-(lines P).card) := by omega
  nlinarith [Nat.mul_le_mul ht ht]

theorem central_not_fit (hn : 2000≤P.card) (hm : 4*(3*h)<7*(P.card-1))
    (hs : Central P h) : ¬OnConic P := by
  obtain ⟨ho,D,hd,he⟩ := hs
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have hh := card_deletion ho hd
  rw [←hF,card_image_of_injective _ F.injective] at hh
  obtain ⟨-,-,-,hq⟩ := deletion_admissible (by omega) ho hd (by omega)
  rw [←hF] at hq
  exact fun h => hq (h.image_affine F)

theorem two_or_three (he : OnEllipse P) (hn : 20≤P.card)
    (hm : 4*(lines P).card<7*P.card) (hf : ¬FitsOrder P (lines P).card) :
    Old P ∨ Triple P := by
  obtain ⟨h,X,f,hl⟩ := from_frame he (by omega) (by omega) hf
  have ht := f.control (k:=4) (by decide) hm
  have hc := f.1.depth
  obtain ⟨F,hs⟩ := f.2
  rcases (show X.card=2 ∨ X.card=3 by omega) with e|e
  · rw [e] at hl
    exact .inl ⟨h,hl,.inl ⟨F,X,two f.1 e,hs.inside⟩⟩
  rw [e] at hl
  refine .inr ⟨h,hl,?_⟩
  rcases three f.1 e with hr|hr
  · exact .inl ⟨F,X,hr,hs.inside⟩
  exact .inr ⟨F,X,hr,hs.inside⟩

theorem fails_old (hn : 2000≤P.card) (hm : 4*(lines P).card<7*(P.card-1))
    (ho : Old P) : ¬FitsOrder P (lines P).card := by
  obtain ⟨h,hl,hs|hs⟩ := ho
  · obtain ⟨X,-,ho⟩ := regular_model (by decide) hs (show 3*h+5≤2*P.card by omega)
    exact ho.fails (by omega)
  intro hf
  have hp := hs.1.pos
  exact central_not_fit hn (by omega) hs (hf.ellipse (by omega)).onConic

theorem fails_triple (hn : 20≤P.card) (hm : 4*(lines P).card<7*P.card)
    (ho : Triple P) : ¬FitsOrder P (lines P).card := by
  obtain ⟨h,hl,hs⟩ := ho
  rw [hl]
  exact (actual_three hs (by omega) (by omega)).2.2.2

theorem window (hg : General P) (hn : 2000≤P.card)
    (hm : 4*(lines P).card<7*(P.card-1)) (hc : NearConic P) :
    ¬FitsOrder P (lines P).card ↔ Old P ∨ Triple P := by
  constructor
  · intro hf
    rcases (conic hg hn (by omega) hc).cases with he|⟨x,hx,he⟩
    · exact two_or_three he (by omega) (by omega) hf
    obtain ⟨h,hs⟩ := centred_strict hg hx he (by omega) hm
    obtain ⟨D,hd,-,hd'⟩ := hs.deletion
    exact .inl ⟨h,hs.directions,.inr ⟨hs.odd,D,hd,hd'⟩⟩
  exact Or.rec (fails_old hn hm) (fails_triple (by omega) (by omega))

theorem before_five (hg : General P) (hn : 2000≤P.card)
    (hm : 3*(lines P).card<5*P.card) (hc : NearConic P) :
    ¬FitsOrder P (lines P).card ↔ Old P := by
  rw [window hg hn (by omega) hc]
  refine ⟨fun h => h.resolve_right ?_,Or.inl⟩
  rintro ⟨h,hl,hs⟩
  have := (actual_three hs (by omega) (by omega)).2.2.1
  omega

theorem convex_window (hg : General P) (hn : 2000≤P.card)
    (hm : 4*(lines P).card<7*(P.card-1))
    (hs : S⊆P) (hv : ∀ x∈S, Vertex S x) (ht : 10^94*P.card^7≤S.card^10) :
    ¬FitsOrder P (lines P).card ↔ Old P ∨ Triple P :=
  window hg hn hm (conic_tenth hg (by omega) (by omega) hs hv ht)

end Bands
end Directions
