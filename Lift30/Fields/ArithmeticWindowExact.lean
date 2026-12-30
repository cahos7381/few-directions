/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowPlan

/-!
# All nonnegative deficits over bounded-order fields, by end layers only
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


variable {M₀ M₁ : Mask} {p v b₀ : Address} {e L₀ : ℕ}

open Hyper

theorem Geometry.valid (o : Geometry K P M₀ h k) (hs : M₀⊆board h k) :
    General P ∧ Over K P := by
  rcases o with ⟨a,w,hf,hc,rfl⟩|⟨rfl,α,δ,hd,rfl⟩|⟨hh,α,β,ha,hb,hf,ht,rfl⟩
  · have hu := image_mono (ellipsePt a w) hs
    rw [ellipse_image] at hu
    exact ⟨UnitSet.general (fun _ hx => hf.unit _ (hu hx)),hc.over (unit_ne hf.anchor) hu⟩
  · have hp : ∀ x∈M₀.image (linePt α δ),Par x := by
      intro x hx
      obtain ⟨p,_,rfl⟩ := mem_image.mp hx
      exact line_par _ _ _
    refine ⟨LineRun.general_of hp,LineRun.over_of (α:=α) hd hp ?_ K⟩
    intro x hx
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    exact ⟨p.1,rfl⟩
  refine ⟨Hyper.general ?_,PairRun.signed_over ha hb hf ?_ ht⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact pair_hyp ha hb hh (hs hp)
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  refine ⟨p.1,?_⟩
  rcases board_two hh (hs hp) with he|⟨_,he⟩
  · left
    apply Complex.ext <;> simp [pairPt,signed,point,he]
  right
  apply Complex.ext <;> simp [pairPt,signed,point,he]

theorem Geometry.deep (o : Geometry K P M₀ h k) (hs : M₀⊆board h k)
    (hb : OrderBound K t) (hn : 3*t+19≤P.card) : depth h s ≤ k := by
  have hp := card_le_card hs
  rw [board_card o.pos,←o.size hs] at hp
  have hh := o.bound hb
  have hk : 3≤k := by
    by_contra! hk
    have := Nat.mul_le_mul_right h (by omega : k+1≤3)
    omega
  by_cases hf : 3≤h
  · unfold depth rounds
    split_ifs <;> omega
  by_contra! he
  have hd := depth_le (h:=h) (s:=s)
  have := Nat.mul_le_mul_right h (by omega : k+1≤7)
  omega

theorem Geometry.missing (o : Geometry K P M₀ h k) (hs : M₀⊆board h k)
    (hm : (codes P).card+s=2*P.card) (hc : k*h+P.card≤(codes P).card+2) :
    (board h k \ M₀).card+s≤h+2 := by
  have hi := card_sdiff_add_card_eq_card hs
  rw [board_card o.pos,←o.size hs,add_mul,one_mul] at hi
  omega

def Classified (K : IntermediateField ℚ ℝ) (P : Finset ℂ) (s : ℕ) : Prop :=
  ∃ F : PlaneMap, ∃ h k M₀, M₀⊆board h k ∧ Geometry K (P.image F) M₀ h k ∧ Boundary M₀ h k s

theorem Classified.result (o : Classified K P s) :
    General P ∧ Over K P ∧ (lines P).card+s=2*P.card := by
  obtain ⟨F,h,k,M₀,hs,hg,hb⟩ := o
  obtain ⟨hu,hv⟩ := hg.valid hs
  have hg' := hu.image_affine F.symm
  have hp := over_image hv F.symm
  rw [image_affine_symm] at hg' hp
  have he := (boundary_iff hg.pos hs hb.1 hb.2.1).mp hb
  rw [←hg.count hs,←hg.size hs,card_codes_affine,card_image_of_injective _ F.injective] at he
  exact ⟨hg',hp,by rwa [card_lines]⟩

theorem classify (hg : General P) (hp : Over K P) (hb : OrderBound K t)
    (hn : 3*t+19≤P.card) (hm : (lines P).card+s=2*P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) : Classified K P s := by
  obtain ⟨F,hF⟩ := global hg hp hb hn (by omega) ha
  obtain ⟨h,k,M₀,hs,hc,hl⟩ := hF.geometry
  have hi := card_image_of_injective P F.injective
  have he : (codes (P.image F)).card+s=2*(P.image F).card := by
    rwa [card_codes_affine,hi,←card_lines]
  refine ⟨F,h,k,M₀,hs,hc,(boundary_iff hc.pos hs (hc.deep hs hb (by omega))
    (hc.missing hs he hl)).mpr ?_⟩
  rwa [←hc.count hs,←hc.size hs]

/-- The inverse classification covers equality at twice the population and
every smaller direction count. Its finite test requires at most seven layers
at each end, three for a saving of two, and one for a saving of three or more. -/
theorem exact_all (red : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t (P : Finset ℂ) s, OrderBound K t →
      N≤P.card → 3*t+19≤P.card →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔ Classified K P s) := by
  obtain ⟨N,hN⟩ := red
  refine ⟨N,fun _ _ P _ hb hn ht => ⟨?_,Classified.result⟩⟩
  rintro ⟨hg,hp,hm⟩
  exact classify hg hp hb ht hm (hN _ hg hn (by omega))

end Directions.BandGap.Lift.Drop.Gram.Window
